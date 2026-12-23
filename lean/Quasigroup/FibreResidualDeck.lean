import Quasigroup.FibreResidualProbe
import Quasigroup.FlagScanDeck

/-! List all probe positions by singleton words and the empty word. Equality of two letters is decided on individual row elements. -/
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

open FibreWindow
variable [Fintype J] [∀ i, Finite (E i)] (L : Rows (ZMod p) E strip)

def dec [DecidableEq J] : DecidableEq (Probe L) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  intro x y
  exact decidable_of_iff (supportTest ∅ (x.val-y.val) = true)
    ((FibreWindow.equal x.val y.val).trans Subtype.ext_iff.symm)

def probes : Fintype (Probe L) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI := alphabet p L.D
  refine Fintype.subtype ((short (Entry (ZMod p) L.D) 1).image assemble) ?_
  intro l
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    exact ⟨X.image Sigma.fst,card_image_le.trans ((short_spec _ _ _).mp hX),sum_based X⟩
  intro h
  obtain ⟨X,hX,rfl⟩ := encode_sparse h
  exact mem_image.mpr ⟨X,(short_spec _ _ _).mpr hX,rfl⟩

def deck [DecidableEq J] : FlagScan.Deck (Probe L) := by
  letI := probes L
  exact ⟨dec L,univ.toList,fun _ => mem_toList.mpr (mem_univ _),nodup_toList _⟩

end QIso.FibreResidual

