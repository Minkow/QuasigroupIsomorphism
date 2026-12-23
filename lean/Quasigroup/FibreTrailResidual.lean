import Quasigroup.FibreTrailTriple

/-! Ternary K.8. A single detector computed before the three maps are chosen suffices, with support parameter 6h+3 at arity three. No implication of arity h+3 is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

variable [DecidableEq α] {G : Finset V.Names} {d : ℕ}
    (s t u : Family.Lift L) (r : Retained L) (size : 3 ≤ a)
    (cover : 2^h*(V.points G).card ≥ Fintype.card α)
    (room : a*(2*h+1) ≤ d)
    (good : ∀ x i, i ∈ insert V.zero G → triple s.map t.map u.map x i = 0)
include r size cover room good

theorem detected (l : Dual k (Space L.D)) (hl : L.boundary.dualMap l = 0) :
    (triple s.induce t.induce u.induce).dualMap l ∈ Z L.boundary d := by
  have start : ∀ x ∈ V.points G, V.label x ∈ insert V.zero G := by
    intro x hx
    rcases (V.in_points G).mp hx with old|new
    · exact mem_insert.mpr (Or.inl ((V.at_zero _).mpr old))
    exact mem_insert_of_mem new
  obtain ⟨S,few,⟨C⟩⟩ := build r size (mem_insert_self _ _) (V.points G) start cover
  exact relation s t u C few room good size l hl

theorem residual {m : Space L.D} (hm : m ∈ (Z L.boundary d).dualCoannihilator) :
    (LinearMap.range L.boundary).mkQ (triple s.induce t.induce u.induce m) = 0 :=
  zero_on_residual _ _ _ (detected s t u r size cover room good) hm

end QIso.FibreTrail

