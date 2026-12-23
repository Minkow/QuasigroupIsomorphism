import Quasigroup.FieldOrder
import Quasigroup.PrefixPool
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.FieldTheory.Finite.Basic

/-! Finiteness comes from bounded point codes. The input division
ring and its module are not assumed to be finite. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Function
universe u v w
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}

theorem short_word (U : List X) {m : ℕ} (len : U.length ≤ m) : U ∈ Prefix.lists univ m := by
  induction m generalizing U with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len),Prefix.lists]
  | succ m ih =>
    cases U with
    | nil => simp [Prefix.lists]
    | cons x U =>
      rw [List.length_cons] at len
      exact mem_insert_of_mem (mem_image.mpr ⟨(x,U),mem_product.mpr
        ⟨mem_univ _,ih _ (Nat.le_of_succ_le_succ len)⟩,rfl⟩)

instance Code.finite : Finite (R.Code h r) := by
  let W := Prefix.lists (univ : Finset X) (slots h r)
  let f (c : R.Code h r) : Finset X × ↥W × X :=
    (c.P,⟨c.U,short_word _ c.length⟩,c.pt)
  apply Finite.of_injective f
  intro a b eq
  have e₁ : a.P = b.P := congrArg Prod.fst eq
  have e₂ : a.U = b.U := congrArg (fun t => t.2.1.val) eq
  have e₃ : a.pt = b.pt := congrArg (fun t => t.2.2) eq
  cases a
  cases b
  simp only at e₁ e₂ e₃
  subst_vars
  rfl

namespace Scene.Model
variable {D : R.Scene h r n} {P : Finset X} {K : Type v} [DivisionRing K]
    {V : Type w} [AddCommGroup V] [Module K V]
    (F : D.Model P K V) {x y : X}

include F

theorem scalars_finite (hx : x ∈ P) (hy : y ∈ P) (pair : R.Apart ∅ x y) : Finite K := by
  have a := D.contains hx pair.left
  have b := D.contains hy pair.symm.left
  have ab : D.joint.Apart ∅ (D.point x) (D.point y) := by
    simpa using (D.original_pair (S := ∅) (by rw [card_empty]; have := D.ranks; omega)).mpr pair
  let A := {k : K // k ≠ 0}
  choose c good _ t tn eq using fun k : A => F.along a b ab k.val k.property
  have inj : Injective (D.joint.direction ∅ ∘ c) := fun i j e => Subtype.ext
    (F.distinguish a b ab (good i) (good j) (tn i) (eq i) (eq j) (direction_iff.mp e))
  have fin : Finite A := Finite.of_injective c inj.of_comp
  apply Finite.of_finite_univ
  have e : Set.univ = insert (0 : K) {k | k ≠ 0} := by ext k; simp [em]
  rw [e,Set.finite_insert]
  exact Set.finite_coe_iff.mp fin

theorem vectors_finite (hx : x ∈ P) (hy : y ∈ P) (pair : R.Apart ∅ x y) : Finite V := by
  haveI := F.scalars_finite hx hy pair
  let f : Option (R.Code h r × K) → V
    | none => 0
    | some (c,k) => k • F.f c
  refine Finite.of_surjective f fun w => ?_
  by_cases z : w = 0
  · exact ⟨none,z.symm⟩
  obtain ⟨c,_,k,eq⟩ := F.covers w z
  exact ⟨some (c,k),eq⟩

theorem prime_power {C : ℕ} (fit : 4*h+4 ≤ n) (line : D.l+2 < C^3)
    (hx : x ∈ P) (hy : y ∈ P) (pair : R.Apart ∅ x y) :
    (∀ a b : K, a*b = b*a) ∧ Nat.card K < 2*C^3 ∧
      ∃ p d : ℕ, p.Prime ∧ 0 < d ∧ CharP K p ∧ Nat.card K = p^d := by
  haveI := F.scalars_finite hx hy pair
  letI := Fintype.ofFinite K
  have bound := F.field_order fit hx hy pair line
  letI : Field K := littleWedderburn K
  obtain ⟨p,ch,d,hp,eq⟩ := FiniteField.card' K
  rw [Nat.card_eq_fintype_card]
  exact ⟨mul_comm,bound,p,d,hp,d.pos,ch,eq⟩

end Scene.Model
end QIso.Geometry.Rank
