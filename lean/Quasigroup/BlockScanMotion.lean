import Quasigroup.BlockScanCells

/-! The splitting criterion depends only on the action on orbit points. It is invariant even when the chosen spanning set moves. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Tensor

def send (g : G) (A : Finset V) := A.image (g • ·)

theorem send_mem (g : G) : g • x ∈ send g A ↔ x ∈ A := by
  rw [send,Finset.mem_image]
  exact ⟨fun ⟨y,h,k⟩ => (MulAction.injective g k) ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem send_inv (g : G) (A : Finset V) : send g⁻¹ (send g A) = A := by
  simp [send,Finset.image_image,Function.comp_def]

theorem send_mul (a b : G) (A : Finset V) : send (a*b) A = send a (send b A) := by
  simp [send,Finset.image_image,Function.comp_def,mul_smul]

theorem send_span (g : G) (h : x ∈ span (ZMod p) (A : Set V)) :
    g • x ∈ span (ZMod p) (send g A : Set V) := by
  let f := (SmallSlot.action G V g).toAddMonoidHom.toZModLinearMap p
  have a : span (ZMod p) (A : Set V) ≤ comap f (span (ZMod p) (send g A : Set V)) :=
    span_le.mpr (fun _ m => subset_span ((send_mem g).mpr m))
  exact a h

theorem send_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (g : G) :
    g • x ∈ span (ZMod p) (send g A : Set V) ↔ x ∈ span (ZMod p) (A : Set V) := by
  refine ⟨fun h => ?_,send_span g⟩
  simpa only [send_inv,inv_smul_smul] using send_span g⁻¹ h

theorem Split.motion (t : Split p O A) (g : G) : Split p (send g O) (send g A) := by
  refine ⟨Finset.image_mono _ t.1,Submodule.disjoint_def.mpr ?_⟩
  intro x a b
  have eq : send g O \ send g A = send g (O \ A) := by
    ext y
    have k := (MulAction.surjective g) y
    obtain ⟨z,rfl⟩ := k
    simp only [Finset.mem_sdiff,send_mem]
  rw [eq] at b
  obtain ⟨y,rfl⟩ := MulAction.surjective g x
  rw [send_iff] at a b
  simp only [Submodule.disjoint_def.mp t.2 _ a b,smul_zero]

end QIso.BlockScan

