import Quasigroup.VectorModelAction
import Quasigroup.PhaseScanRelation

/-! A layer supplies the erased witness for its column model. Its equality equations, coarse relations and every reduced relation use the identical permutation and offset data. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {A : Type t} [AddCommGroup A] {P : Action G I A R}
    (h : P.Layer (groupOf S))
include h

theorem witness : Witness S P.offset P.perm := by
  have eq : vectors S P.offset = (imageRows P.L).range := PhaseScan.columns h
  refine ⟨h.fix,P.compose,?_,?_⟩
  · intro g v m
    rw [eq] at m ⊢
    obtain ⟨a,rfl⟩ := m
    obtain ⟨T,t⟩ := P.transport g
    exact ⟨T a,funext fun i => (t i a).symm⟩
  intro v
  rw [eq]
  constructor
  · rintro ⟨a,rfl⟩
    exact h.lift a
  rintro ⟨g,m,rfl⟩
  obtain ⟨a,e⟩ := h.offset g m
  exact ⟨a,e.symm⟩

theorem relations {D : Type r} [AddCommGroup D] (f : R →+ D) (i : Eight I) :
    delta ((action (witness h)).reduce f).L i = 0 ↔ delta (P.reduce f).L i = 0 := by
  rw [PhaseScan.relation (PhaseScan.lower (layer (witness h)) f),
    PhaseScan.relation (PhaseScan.lower h f)]
  rfl

theorem exact_iff {Z : Type r} (b c : Pattern I R Z) (g : G) :
    (action (witness h)).Exact b c g ↔ P.Exact b c g := Iff.rfl

end QIso.VectorModel

