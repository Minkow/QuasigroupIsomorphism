import Supplement.Rotation.Trace

/-!
# Extending the rotation by the identity

The exponent q² recovers the rotation and kills a commuting
unipotent packet. The proof only uses the two active coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

def rot (e : i ≠ j) (a : K) : SpecialLinearGroup N K :=
  move K e (-1) * move K e.symm 1 * move K e (a-1)

theorem left (e : i ≠ j) (a : K) (v : N → K) :
    (rot e a • v) i = -v j := by
  simp [rot,MulAction.mul_smul,Special.action,Pi.single_eq_of_ne,e,e.symm]

theorem right (e : i ≠ j) (a : K) (v : N → K) :
    (rot e a • v) j = v i+a*v j := by
  simp [rot,MulAction.mul_smul,Special.action,Pi.single_eq_of_ne,e.symm]
  ring

theorem off (e : i ≠ j) (a : K) (v : N → K) (p : k ≠ i) (q : k ≠ j) :
    (rot e a • v) k = v k := by
  simp [rot,MulAction.mul_smul,Special.action,Pi.single_eq_of_ne,p,q]

theorem off_pow (e : i ≠ j) (a : K) (v : N → K) (p : k ≠ i) (q : k ≠ j) (m : ℕ) :
    (rot e a ^ m • v) k = v k := by
  induction m with
  | zero => rw [pow_zero,one_smul]
  | succ m ih => rw [pow_succ',MulAction.mul_smul,off _ _ _ p q,ih]

theorem active (e : i ≠ j) (a : K) (v : N → K) (m : ℕ) :
    (rot e a ^ m • v) i = (plane a ^ m) 0 0*v i+(plane a ^ m) 0 1*v j ∧
    (rot e a ^ m • v) j = (plane a ^ m) 1 0*v i+(plane a ^ m) 1 1*v j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',MulAction.mul_smul,left,right,ih.1,ih.2,pow_succ']
    simp [Matrix.mul_apply,Fin.sum_univ_two,plane]
    constructor <;> ring

theorem frobenius [Fintype K] (e : i ≠ j) {a : K} (u : a ≠ 0) (s : a^2 ≠ 4) :
    rot e a ^ Fintype.card K = rot e a ∨ rot e a ^ Fintype.card K = (rot e a)⁻¹ := by
  rcases powers a u s with ⟨b,c,d,f⟩|⟨b,c,d,f⟩
  · left
    apply Special.columns
    intro l
    funext k
    by_cases x : k = i
    · subst k
      rw [(active e a _ _).1,left,b,c,zero_mul,zero_add,neg_one_mul]
    by_cases y : k = j
    · subst k
      rw [(active e a _ _).2,right,d,f,one_mul]
    rw [off_pow _ _ _ x y,off _ _ _ x y]
  right
  rw [eq_inv_iff_mul_eq_one]
  apply Special.columns
  intro l
  rw [MulAction.mul_smul,one_smul]
  funext k
  by_cases x : k = i
  · subst k
    rw [(active e a _ _).1,left,right,b,c]
    ring
  by_cases y : k = j
  · subst k
    rw [(active e a _ _).2,left,right,d,f]
    ring
  rw [off_pow _ _ _ x y,off _ _ _ x y]

theorem recover [Fintype K] (e : i ≠ j) {a : K} (u : a ≠ 0) (s : a^2 ≠ 4) :
    rot e a ^ (Fintype.card K)^2 = rot e a := by
  rw [sq,pow_mul]
  rcases frobenius e u s with h|h
  · rw [h,h]
  rw [h,inv_pow,h,inv_inv]

end QIso.Supplement.Rotation
