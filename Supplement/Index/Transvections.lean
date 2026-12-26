import Supplement.Index.RectangleDegree
import Supplement.Recognition.LinearShear

/-!
# Elementary operations in the derived linear group

Both conjugation identities are proved on vectors. The column
operation uses the negative coefficient on the conjugating element.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Subgroup Module Recognition
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] {I : Type} (D : Basis I K V) (hi : 35 < finrank K V)
  {i j k l : I}

omit [Finite K] [Finite V] in
theorem same (i : I) : D.coord i (D i) = 1 := by simp [Basis.coord_apply]

omit [Finite K] [Finite V] in
theorem different (n : i ≠ j) : D.coord i (D j) = 0 := by
  simp [Basis.coord_apply,n.symm]

include hi in
theorem exists_element (n : i ≠ j) (a : K) :
    ∃ g : Special K V, ∀ v, g.val v = v + (a*D.coord j v) • D i := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  exact transvection p hi (D i) (a • D.coord j) (by simp [different D n.symm])

def elt (hi : 35 < finrank K V) (n : i ≠ j) (a : K) : Special K V :=
  (exists_element D hi n a).choose

theorem apply_elt (n : i ≠ j) (a : K) (v : V) :
    (elt D hi n a).val v = v + (a*D.coord j v) • D i :=
  (exists_element D hi n a).choose_spec v

theorem read (n : i ≠ j) (p : k ≠ i) (a : K) (v : V) :
    D.coord k ((elt D hi n a).val v) = D.coord k v := by
  rw [apply_elt,map_add,map_smul,different D p,smul_zero,add_zero]

theorem chain (n : i ≠ j) (a : K) (v : V) :
    D.coord i ((elt D hi n a).val v) = D.coord i v + a * D.coord j v := by
  rw [apply_elt,map_add,map_smul,same,smul_eq_mul,mul_one]

theorem add (n : i ≠ j) (a b : K) : elt D hi n (a+b) = elt D hi n a * elt D hi n b := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change _ = (elt D hi n a).val ((elt D hi n b).val v)
  rw [apply_elt,apply_elt D hi n a,read _ _ _ n.symm,apply_elt,add_mul,add_smul]
  abel

theorem commute (n : i ≠ j) (p : k ≠ l) (a b : K) (s : j ≠ k) (t : l ≠ i) :
    Commute (elt D hi n a) (elt D hi p b) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (elt D hi n a).val ((elt D hi p b).val v) = (elt D hi p b).val ((elt D hi n a).val v)
  rw [apply_elt D hi n a,read _ _ _ s,apply_elt D hi p b ((elt D hi n a).val v),read _ _ _ t,
    apply_elt,apply_elt]
  abel

theorem nontrivial (n : i ≠ j) : elt D hi n 1 ≠ 1 := by
  intro e
  have t := apply_elt D hi n 1 (D j)
  rw [e,same,mul_one,one_smul] at t
  exact D.ne_zero i (add_left_cancel (t.symm.trans (add_zero _).symm))

end QIso.Supplement.Index.Linear
