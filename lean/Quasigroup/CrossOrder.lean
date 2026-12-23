import Quasigroup.CrossSection

/-! Bound the cardinality of every subfamily of simultaneous
lifts, including triples with repeated entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type v} [Group W] {π : G →* W}

variable {I : Type w} {s : I → W} {q : ℕ}

theorem generated_card [Finite W] [Fintype I] (comm : ∀ i j, Commute (s i) (s j))
    (pos : 0 < q) (per : ∀ i, s i ^ q = 1) :
    Nat.card (closure (Set.range s)) ≤ q^Fintype.card I := by
  have all : ∀ x ∈ Set.range s, ∀ y ∈ Set.range s, x*y = y*x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (comm i j).eq
  let J := closure (Set.range s)
  letI := closureCommGroupOfComm all
  let t : I → J := fun i => ⟨s i,subset_closure (Set.mem_range_self i)⟩
  let F : (∀ i, ↥(zpowers (t i))) →* J := {
    toFun v := ∏ i, (v i).val
    map_one' := Finset.prod_eq_one (fun _ _ => rfl)
    map_mul' _ _ := Finset.prod_mul_distrib }
  have le : J ≤ F.range.map J.subtype := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨t i,?_,rfl⟩
    let y : zpowers (t i) := ⟨t i,mem_zpowers _⟩
    let x := Pi.mulSingle (M := fun i => ↥(zpowers (t i))) i y
    refine ⟨x,?_⟩
    change ∏ j, (x j).val = t i
    rw [Finset.prod_eq_single i]
    · rw [show x i = y from Pi.mulSingle_eq_same _ _]
    · intro j _ e
      rw [show x j = 1 from Pi.mulSingle_eq_of_ne e _]
      rfl
    simp
  have sur : Function.Surjective F := by
    intro a
    obtain ⟨b,m,e⟩ := le a.property
    exact (show b = a from Subtype.ext e) ▸ m
  apply (Nat.card_le_card_of_surjective F sur).trans
  rw [Nat.card_pi,←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  rw [Nat.card_zpowers]
  exact orderOf_le_of_pow_eq_one pos (Subtype.ext (per i))

structure Lift (π : G →* W) (s : I → W) (q : ℕ) where
  t : I → G
  change : ∀ i, π (t i) = s i
  commute : ∀ i j, Commute (t i) (t j)
  per : ∀ i, t i ^ q = 1
  faithful : Function.Injective (π.restrict (closure (Set.range t)))

theorem Lift.small [Finite G] (d : Lift π s q) (h : 0 < q) (k : q ≤ 5)
    (v : Fin 3 → I) : Nat.card (closure (Set.range (d.t ∘ v))) ≤ 125 := by
  apply (generated_card (s := d.t ∘ v) (fun i j => d.commute (v i) (v j)) h
    (fun i => d.per (v i))).trans
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_left k 3

end QIso.Cross
