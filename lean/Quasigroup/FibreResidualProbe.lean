import Quasigroup.FibreWindowSearch
import Quasigroup.FibreWindowStage

/-! Single-row dual vectors suffice as permutation positions. They share a single zero position, including when no rows exist. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

def Probe (L : Rows (ZMod p) E strip) := ↥(sparse (ZMod p) L.D 1)

def pack (x : Space L.D) : Probe L → ZMod p := fun y => y.val x

theorem injective : Function.Injective (pack (L := L)) := by
  intro x y e
  funext j
  by_contra h
  obtain ⟨l,t,_⟩ := (⊥ : Submodule (ZMod p) (L.D j)).exists_dual_map_eq_bot_of_notMem
    (show x j - y j ∉ (⊥ : Submodule (ZMod p) (L.D j)) from sub_ne_zero.mpr h) inferInstance
  let q : Probe L := ⟨onSlot (ZMod p) L.D j l,{j},by simp,one_slot _ _⟩
  exact t (by rw [map_sub,sub_eq_zero]; exact congrFun e q)

instance [Fintype J] [∀ i, Finite (E i)] : Finite (Probe L) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI := Finite.of_equiv _ (dualEquiv (ZMod p) (Space L.D)).toEquiv
  unfold Probe
  infer_instance

theorem probe_size [Fintype J] [∀ i, Finite (E i)] {n : ℕ} (bound : ∀ j, Nat.card (L.D j) ≤ n) :
    Nat.card (Probe L) ≤ Nat.card J * n + 1 := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  rw [Probe,Nat.card_coe_set_eq]
  simpa only [pow_one] using (sparse_size (ZMod p) bound 1)

end QIso.FibreResidual

