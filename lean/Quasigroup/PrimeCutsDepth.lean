import Quasigroup.PrimeCutsKernel

/-! If the old kernel has derived length s, the exact new kernel has derived length at most s plus a common ceiling logarithm of the dimensions. No group classification is used here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Separation
variable {I : Type u} (D : I → Input G)

theorem intrinsic (H : Subgroup G) (j : ℕ) :
    (derivedSeries H j).map H.subtype = derived H j := by
  induction j with
  | zero => rw [derivedSeries_zero,←MonoidHom.range_eq_map,range_subtype]; rfl
  | succ j ih => rw [derivedSeries_succ,map_commutator,ih]; rfl

theorem join (H : Subgroup G) (r s : ℕ) :
    derived H (r+s) = derived (derived H r) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [←Nat.add_assoc,derived,ih]
    rfl

theorem depth {r s : ℕ} (m : ∀ i, (D i).d ≤ 2^r) (old : derived (start D) s = ⊥) :
    derived (kernel D) (r+s) = ⊥ := by
  rw [join]
  exact bot_unique ((derived_mono (derived_bound D m) _).trans old.le)

theorem soluble {r : ℕ} (m : ∀ i, (D i).d ≤ 2^r) (old : IsSolvable (start D)) :
    IsSolvable (kernel D) := by
  obtain ⟨s,h⟩ := old.solvable
  refine ⟨⟨r+s,?_⟩⟩
  rw [←Subgroup.map_eq_bot_iff_of_injective _ (kernel D).subtype_injective,intrinsic]
  exact depth D m (by rw [←intrinsic,h,Subgroup.map_bot])

theorem faithful {r : ℕ} (m : ∀ i, (D i).d ≤ 2^r) (jointly : start D = ⊥) :
    derived (kernel D) r = ⊥ :=
  bot_unique ((derived_bound D m).trans jointly.le)

end QIso.PrimeCuts

