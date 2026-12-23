import Quasigroup.DetectorRead

/-! The two-sided action on additive maps. Keeping the output in a subspace does not require a new ambient representation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

def both (H A V : Type*) [Group H] [AddCommGroup A] [AddCommGroup V]
    [DistribMulAction H A] [DistribMulAction H V] : DistribMulAction H (A →+ V) where
  smul h f := (DistribMulAction.toAddMonoidHom V h).comp
    (f.comp (DistribMulAction.toAddMonoidHom A h⁻¹))
  smul_add h f g := by
    ext x
    exact smul_add h (f (h⁻¹ • x)) (g (h⁻¹ • x))
  smul_zero h := by ext; exact smul_zero h
  one_smul f := by
    ext x
    change (1 : H) • f ((1 : H)⁻¹ • x) = f x
    rw [inv_one,one_smul,one_smul]
  mul_smul g h f := by
    ext x
    change (g*h) • f ((g*h)⁻¹ • x) = g • h • f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev,mul_smul,mul_smul]

def mapsSMul (H A V : Type*) [Group H] [AddCommGroup A] [AddCommGroup V]
    [DistribMulAction H A] [DistribMulAction H V] : SMul H (A →+ V) :=
  @MulAction.toSMul H (A →+ V) _ (both H A V).toMulAction

attribute [local instance high] both mapsSMul

theorem both_apply (h : H) (f : A →+ V) (x : A) :
    (h • f) x = h • f (h⁻¹ • x) := rfl

def maps (A : Type*) [AddCommGroup A] (D : AddSubgroup V) : AddSubgroup (A →+ V) where
  carrier := {f | ∀ x, f x ∈ D}
  zero_mem' := fun _ => D.zero_mem
  add_mem' := fun h k x => D.add_mem (h x) (k x)
  neg_mem' := fun h x => D.neg_mem (h x)

theorem maps_stable (h : InvariantUnder H D) : InvariantUnder H (maps A D) :=
  fun g _ hf x => h g _ (hf (g⁻¹ • x))

omit [DistribMulAction H V] [DistribMulAction H A] in
theorem maps_mono (l : D ≤ E) : maps A D ≤ maps A E :=
  fun _ h x => l (h x)

end QIso.Detector

