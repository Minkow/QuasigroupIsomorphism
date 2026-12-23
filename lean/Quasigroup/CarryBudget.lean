import Quasigroup.CarryCertified

/-! Separate absolute order, occupied positions and the small-section budget. This calculation uses only the current table and the accumulated axis list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}

variable {l : List Axis.{u}} {d c : ℝ} (a : Hit o)

theorem joint_order (D : Cover a.group (space l).T) (visible : H.level ≤ d)
    (room : volume l ≤ 2*d) :
    bits D.joint ≤ 5*d^2+d := by
  have v := (bits_mono D.joint.subtype D.joint.subtype_injective).trans_eq prod_bits
  have p : 0 ≤ H.level := logCount_nonneg _
  exact v.trans (by nlinarith [a.bits,space_bits l,volume_nonneg l])

def kernelAction (D : Cover a.group (space l).T) : D.matrices.ker →* Perm ↥H.S :=
  (o.action a.record).comp (D.silent.subtype.comp D.into)

omit [Fintype α] in
theorem kernel_faithful (D : Cover a.group (space l).T) :
    Function.Injective (kernelAction a D) :=
  (o.faithful a.record).comp (D.silent.subtype_injective.comp D.faithful)

theorem kernel_auto (D : Cover a.group (space l).T) (x : D.matrices.ker) :
    (P.restrict H.closed).Iso (P.restrict H.closed) (kernelAction a D x) :=
  o.automorphisms a.record ⟨(D.into x).val,rfl⟩

theorem mass {w : ℝ} (o₁ : PrimitivePrice.{u}) (o₂ : PrimitiveLinear.{u} w)
    (o₃ : Schreier.{u}) (o₄ : PrimitiveSize.{u})
    (D : Cover a.group (space l).T) (cost : Cap D.silent (c*d))
    (visible : H.level ≤ d) (hc : 0 ≤ c) :
    xi D.matrices.ker ≤ 5*tableConstant w*Real.sqrt c*(d*Real.sqrt d) := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  exact kernel_mass o₁ o₂ o₃ o₄ (P.restrict H.closed) (kernelAction a D)
    (kernel_faithful _ _) (kernel_auto _ _) (D.kernel cost)
    (by rw [Fintype.card_coe]; exact visible) hc

end QIso.Carry

