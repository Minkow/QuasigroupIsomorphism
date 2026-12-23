import Quasigroup.FinestFixed
import Quasigroup.FinestCharacteristic

/-! The kernel of every irreducible flag in a faithful action is the p-core, hence independent of the series. Its nilpotency class and derived length have dimension bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable (S : Series p G V)

namespace Series
variable (f : Function.Injective (SmallSlot.action G V))

theorem contains_core : core p G ≤ S.changeGroup.ker := by
  apply sSup_le
  rintro H ⟨n,pg⟩ g a
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  funext i
  exact AddEquiv.ext fun x => (S.A i).killed H pg x g a

include f

theorem kernel_eq : S.changeGroup.ker = core p G :=
  le_antisymm (le_sSup (show S.changeGroup.ker ∈ {H : Subgroup G | H.Normal ∧ IsPGroup p H}
    from ⟨inferInstance,S.prime_kernel f⟩)) S.contains_core

include S in
theorem core_prime : IsPGroup p (core p G) := (S.kernel_eq f) ▸ S.prime_kernel f

theorem intrinsic [Finite G] (l : ℕ) :
    (Cut.residual (p^(l^2)) (⊤ : Subgroup S.W)).comap S.changeGroup = domain p l G :=
  preimage l S.full (S.kernel_eq f)

include S in
theorem class_dimension : Separation.ClassLE (core p G) (finrank (ZMod p) V - 1) := by
  rw [←S.kernel_eq f]
  exact bot_unique ((level_shifts _ V _).trans (S.clear f (by have := S.height; omega)).le)

include S in
theorem log_dimension {r : ℕ} (room : finrank (ZMod p) V ≤ 2^r) :
    Separation.derived (core p G) r = ⊥ :=
  (S.kernel_eq f) ▸ S.log_bound f (S.height.trans room)

end Series

end QIso.Finest

