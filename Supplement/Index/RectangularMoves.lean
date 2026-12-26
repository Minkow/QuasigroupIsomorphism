import Supplement.Index.Transvections

/-!
# Row and column additions by conjugation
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

theorem row_add (n : i ≠ j) (p : j ≠ k) (r : i ≠ k) (a t : K) :
    elt D hi n a * elt D hi p t * (elt D hi n a)⁻¹ =
      elt D hi p t * elt D hi r (a*t) := by
  apply mul_inv_eq_of_eq_mul
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (elt D hi n a).val ((elt D hi p t).val v) =
    (elt D hi p t).val ((elt D hi r (a*t)).val ((elt D hi n a).val v))
  rw [apply_elt D hi n a,chain,
    apply_elt D hi p t ((elt D hi r (a*t)).val _),read D hi r r.symm,
    apply_elt D hi r,read D hi n r.symm,apply_elt,apply_elt,mul_add,add_smul,mul_assoc]
  abel

theorem column_add (n : i ≠ j) (p : j ≠ k) (r : i ≠ k) (a t : K) :
    elt D hi p (-a) * elt D hi n t * (elt D hi p (-a))⁻¹ =
      elt D hi n t * elt D hi r (a*t) := by
  apply mul_inv_eq_of_eq_mul
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (elt D hi p (-a)).val ((elt D hi n t).val v) =
    (elt D hi n t).val ((elt D hi r (a*t)).val ((elt D hi p (-a)).val v))
  rw [apply_elt D hi p (-a),read D hi n r.symm,
    apply_elt D hi n t ((elt D hi r (a*t)).val _),read D hi r n.symm,
    apply_elt D hi r,read D hi p p.symm,chain,apply_elt,apply_elt,
    mul_add,add_smul,neg_mul,mul_neg,mul_left_comm t a,←mul_assoc a t]
  simp only [neg_smul]
  abel

def array (D : Basis (Bool ⊕ I) K V) (hi : 35 < finrank K V)
    (b : Bool) (i : I) (t : K) : Special K V :=
  elt D hi (show Sum.inl b ≠ Sum.inr i by simp) t

section
variable (D : Basis (Bool ⊕ I) K V)

theorem laws : Root.Laws (array D hi) := fun _ _ _ _ => add _ _ _ _ _

theorem central : Root.Central (array D hi) := by
  intro b i t c j s d k u
  have e : Commute (array D hi b i t) (array D hi c j s) :=
    commute D hi _ _ _ _ (by simp) (by simp)
  rw [commutatorElement_eq_one_iff_mul_comm.mpr e.eq]
  exact Commute.one_right _

theorem columns : Root.ColumnMoves (array D hi) := by
  intro i j n a
  have m : (Sum.inr j : Bool ⊕ I) ≠ Sum.inr i := mt Sum.inr.inj n.symm
  refine ⟨elt D hi m (-a),fun b t => column_add _ _ _ _ _ _ _,?_⟩
  intro b k p t
  exact mul_inv_eq_of_eq_mul (commute D hi m (show Sum.inl b ≠ Sum.inr k by simp)
    (-a) t (by simp) (mt Sum.inr.inj p)).eq

theorem rows : Root.RowMoves (array D hi) := by
  intro b
  have m : (Sum.inl b : Bool ⊕ I) ≠ Sum.inl (!b) := by simp
  refine ⟨elt D hi m 1,?_,?_⟩
  · intro i t
    exact mul_inv_eq_of_eq_mul (commute D hi m (show Sum.inl b ≠ Sum.inr i by simp)
      1 t m.symm (by simp)).eq
  intro i t
  simpa only [one_mul] using row_add D hi m (show Sum.inl (!b) ≠ Sum.inr i by simp)
    (show Sum.inl b ≠ Sum.inr i by simp) 1 t

end
end QIso.Supplement.Index.Linear
