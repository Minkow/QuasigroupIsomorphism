import Quasigroup.DetectorMinimal

/-! Linear selection from a total additive relation over the prime field. The selected map need not be equivariant. -/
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

variable {A : Type i} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] [Module (ZMod p) A]

theorem realize (p : ℕ) [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V] (C : A → V → Prop) (z : C 0 0)
    (sub : ∀ {x a y b}, C x a → C y b → C (x-y) (a-b)) (ok : ∀ x, ∃ a, C x a) :
    ∃ f : A →+ V, ∀ x, C x (f x) := by
  let b := Module.Free.chooseBasis (ZMod p) A
  choose r hr using ok
  let L := b.constr (ZMod p) (r ∘ b)
  let E := AddSubgroup.ofSub {x | C x (L x)} ⟨0,by simpa using z⟩ (by
    intro x hx y hy
    change C (x + -y) (L (x + -y))
    simpa [sub_eq_add_neg] using sub hx hy)
  have top : (⊤ : Submodule (ZMod p) A) ≤ AddSubgroup.toZModSubmodule p E := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change C (b i) (L (b i))
    rw [show L (b i) = r (b i) from b.constr_basis (ZMod p) (r ∘ b) i]
    exact hr _
  exact ⟨L.toAddMonoidHom,fun x => top (Submodule.mem_top)⟩

end QIso.Detector

