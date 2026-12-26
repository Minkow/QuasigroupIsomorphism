import Supplement.ScalarCharacters
import Quasigroup.ShortList
import Quasigroup.SocleAut

/-!
# Counting automorphisms and scalar characters
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup Short Diagonal
universe v w u
variable {G : Type v} [Group G] [Finite G]

theorem difference_count {A : Type v} {B : Type w} {C : Type u} [Group B] [Finite C]
    (f : A → B) (inj : Function.Injective f) (label : A → C) (good : B → Prop) [Finite {b // good b}]
    (sep : ∀ x y, label x = label y → good ((f y)⁻¹ * f x)) :
    Nat.card A ≤ Nat.card C * Nat.card {b // good b} := by
  choose r hr using fun s : Set.range label => s.property
  let a (x : A) : Set.range label := ⟨_,x,rfl⟩
  let j (x : A) : C × {b // good b} := (label x,⟨_,sep x (r (a x)) (hr (a x)).symm⟩)
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  intro x y e
  have t : a x = a y := Subtype.ext (congrArg Prod.fst e)
  have d : (f (r (a x)))⁻¹ * f x = (f (r (a y)))⁻¹ * f y :=
    congrArg Subtype.val (congrArg Prod.snd e)
  rw [t] at d
  exact inj (mul_left_cancel d)

theorem label_count {T : Type w} {L : Type u} [Finite L] (D : Subgroup G)
    (p : T → G) (hi : Function.Injective p) (h : T → L)
    (sep : ∀ x y, h x = h y → (p y)⁻¹ * p x ∈ D) :
    Nat.card T ≤ Nat.card L * Nat.card D := by
  exact difference_count p hi h (· ∈ D) sep

def finite_chars (G : Type v) [MulOneClass G] [Finite G] (K : Type w) [Field K] [Finite K] :
    Finite (G →* K) :=
  Finite.of_injective (fun f : G →* K => (f : G → K))
    (fun _ _ e => MonoidHom.ext (congrFun e))

theorem characters (G : Type v) [MulOneClass G] [Finite G] (K : Type w) [Field K] [Finite K] :
    Nat.card (G →* K) ≤ Nat.card G := by
  letI := finite_chars G K
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (G →* K)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa only [Module.finrank_pi] using
    (linearIndependent_monoidHom G K).fintype_card_le_finrank

theorem aut_log (G : Type v) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ Nat.card G ^ Nat.log 2 (Nat.card G) := by
  letI := Fintype.ofFinite G
  let test (x : G) (l : List G) := decide (x ∈ groupOf l)
  have ok (x : G) (l : List G) : test x l = true ↔ x ∈ groupOf l := decide_eq_true_iff
  let a := (Finset.univ : Finset G).toList
  let b := select test a
  have top : groupOf b = ⊤ := by
    rw [show groupOf b = groupOf a from generates ok a]
    have e : {g | g ∈ a} = Set.univ := by ext; simp [a]
    rw [groupOf,e,Subgroup.closure_univ]
  have short' : 2^b.length ≤ Nat.card G := by
    have h : 2^b.length ≤ Nat.card (groupOf b) := short ok a
    rwa [top,card_top] at h
  let j (e : MulAut G) (i : Fin b.length) := e (b.get i)
  have hi : Function.Injective j := by
    intro e d h
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense (show Subgroup.closure {g | g ∈ b} = ⊤ from top)
    intro x hx
    obtain ⟨i,rfl⟩ := List.get_of_mem (show x ∈ b from hx)
    exact congrFun h i
  have n := Nat.card_le_card_of_injective j hi
  rw [Nat.card_fun,Nat.card_fin] at n
  exact n.trans (Nat.pow_le_pow_right Nat.card_pos
    (Nat.le_log_of_pow_le (by decide) short'))

theorem aut_two [IsSimpleGroup G] (two : Factors.PairGeneration.{v}) (na : Nonabelian G) :
    Nat.card (MulAut G) ≤ Nat.card G ^ 2 := by
  obtain ⟨x,y,gen⟩ := two G na
  let j (e : MulAut G) := (e x,e y)
  rw [sq,←Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  intro e d h
  apply MulEquiv.toMonoidHom_injective
  apply MonoidHom.eq_of_eqOn_dense gen
  intro a ha
  rcases ha with rfl|ha
  · exact congrArg Prod.fst h
  obtain rfl : a = y := ha
  exact congrArg Prod.snd h

end QIso.Supplement.Index
