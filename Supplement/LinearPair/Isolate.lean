import Supplement.LinearPair.Squares

/-!
# Isolating a root from two generators

Write Y = U(1)P with P a signed cycle, and let D be diagonal.
Then Y D Y⁻¹ = U(1−μ)S with S = P D P⁻¹. Since D and S commute,
the commutator with D isolates U((λ−1)(1−μ)). Here λ and μ
are the respective multipliers on the chosen root subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}
open BlockTest.Standard
attribute [local instance] naturalAction
variable {g d s : SpecialLinearGroup N K} {σ : Equiv.Perm N} {c : N → Kˣ}
  {H : Subgroup (SpecialLinearGroup N K)}

theorem isolate (e : i ≠ j) {l r : K} (nl : l ≠ 1) (nr : r ≠ 1)
    (rot : g * d = s * g) (comm : Commute d s)
    (left : ∀ a, d * move K e a = move K e (l*a) * d)
    (right : s * move K e 1 = move K e r * s)
    (m : d ∈ H) (u : move K e 1 * g ∈ H) : ∃ x : K, x ≠ 0 ∧ move K e x ∈ H := by
  have p : move K e (1-r) * s ∈ H := by
    apply (H.mul_mem_cancel_right u).mp
    have eq : move K e (1-r) * s * (move K e 1 * g) = move K e 1 * g * d := by
      rw [mul_assoc (move K e 1),rot,←mul_assoc (move K e (1-r) * s),
        mul_assoc (move K e (1-r)),right,←mul_assoc,Steinberg.add_move,sub_add_cancel,mul_assoc]
    exact eq.symm ▸ H.mul_mem u m
  refine ⟨l*(1-r)-(1-r),?_,?_⟩
  · rw [←sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr nl) (sub_ne_zero.mpr nr.symm)
  apply (H.mul_mem_cancel_right (H.mul_mem p m)).mp
  rw [←mul_assoc,←mul_assoc,Steinberg.add_move,sub_add_cancel,mul_assoc,←comm.eq,
    ←mul_assoc,←left,mul_assoc]
  exact H.mul_mem m p

omit [Fintype N] in
theorem unequal {a : K} (nz : a ≠ 0) (sq : a^2 ≠ 1) (e : ∀ i, i ≠ σ i) (i : N) :
    balance (σ i) (σ (σ i)) a i ≠ balance (σ i) (σ (σ i)) a (σ i) := by
  have one : a ≠ 1 := fun h => sq (by rw [h,one_pow])
  have inv : a⁻¹ ≠ a := fun h => sq (by rw [_root_.sq,←mul_inv_cancel₀ nz,h])
  simp only [balance,if_neg (e i),ite_true]
  split
  · exact inv
  exact one.symm

theorem rotate (w : Signed g σ c) (e : ∀ i, i ≠ σ i) (i : N)
    {a : K} (nz : a ≠ 0) (sq : a^2 ≠ 1)
    (h : d.val = _root_.Matrix.diagonal (balance i (σ i) a))
    (m : d ∈ H) (u : move K (e i) 1 * g ∈ H) :
    ∃ x : K, x ≠ 0 ∧ move K (e i) x ∈ H := by
  obtain ⟨s,_,t⟩ := contains_pair (H := ⊤) (fun _ _ _ _ => trivial) (e (σ i)) nz
  let f := balance (σ i) (σ (σ i)) a
  have tr : f = balance i (σ i) a ∘ σ.symm := by
    funext j
    obtain ⟨k,rfl⟩ := σ.surjective j
    simp [f,balance]
  have rot := w.diagonal h (s := s) (by rw [←tr]; exact t)
  have comm : Commute d s := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,h,t,
      _root_.Matrix.diagonal_mul_diagonal,_root_.Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have val : f (σ i) = a := if_pos rfl
  let r := f i / f (σ i)
  have non : f (σ i) ≠ 0 := val.trans_ne nz
  have nr : r ≠ 1 := fun k => unequal nz sq e i ((div_eq_one_iff_eq non).mp k)
  apply isolate (e i) sq nr rot comm _ _ m u
  · intro b
    apply diagonal_action h (e i)
    simp only [balance,ite_true,if_neg (e i).symm]
    rw [_root_.sq,mul_inv_cancel_right₀ nz]
  have eq : f i = r * f (σ i) := (div_mul_cancel₀ _ non).symm
  simpa only [mul_one] using diagonal_action t (e i) 1 r eq

end QIso.Supplement.SL
