import Quasigroup.RecordTranslate
import Quasigroup.RecordProcedures

/-! Equality of arbitrary translated records requires just one
comparison with a trivial subgroup. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
namespace Relation
variable {R : Type v} (A : Relation G R) (solveOne : G → List G → R → R → State G)

def Correct := ∀ r S x y, (reply (solveOne r S x y)).Correct
    (fun g => g ∈ coset r (groupOf S) ∧ A.allows x y g)

variable (ok : A.Correct solveOne)

def test (a : G) (x y : R) := (solveOne a [] x y).isSome

include ok in
theorem test_eq (a : G) (x y : R) :
    test solveOne a x y = true ↔ A.allows x y a := by
  have h := ok a [] x y
  have b : groupOf ([] : List G) = ⊥ := by simp [groupOf]
  have single (g : G) : g ∈ coset a (groupOf []) ↔ a = g := by
    change a⁻¹*g ∈ groupOf [] ↔ a = g
    rw [b,Subgroup.mem_bot,inv_mul_eq_one]
  unfold test
  cases e : solveOne a [] x y with
  | none =>
    rw [e] at h
    exact ⟨fun z => by contradiction,fun t =>
      False.elim ((h a).mp ⟨(single a).mpr rfl,t⟩)⟩
  | some v =>
    obtain ⟨g,S⟩ := v
    rw [e] at h
    obtain ⟨m,t⟩ := Reply.contains h
    rw [(single g).mp m]
    exact iff_of_true rfl t

def decideEq (ok : A.Correct solveOne) : DecidableEq A.Class :=
  @Quotient.decidableEq _ A.classes (fun p q =>
    decidable_of_iff _ (A.test_eq solveOne ok (q.1⁻¹*p.1) p.2 q.2))

noncomputable def onClasses
    (colors : List G → List A.Class → (A.Class → Bool) → (A.Class → Bool) → State G) :
    Procedures G A.Class where
  compare r S p q := compare solveOne r S p.out.1 q.out.1 p.out.2 q.out.2
  colors := colors

include ok in
theorem translated (m : ℕ)
    (colors : List G → List A.Class → (A.Class → Bool) → (A.Class → Bool) → State G)
    (valid : ∀ S (D : List A.Class), Stable S D → D.length ≤ m →
      ∀ c d, (reply (colors S D c d)).Correct (Color S D c d)) :
    Exact (A.onClasses solveOne colors) m := by
  refine ⟨?_,valid⟩
  intro r S p q
  have h := A.compare_ok solveOne ok r S p.out.1 q.out.1 p.out.2 q.out.2
  have lift (z : A.Class) : A.tag z.out.1 z.out.2 = z := Quotient.out_eq z
  rw [lift,lift] at h
  exact h

end Relation
end QIso.Records
