import Quasigroup.LayerCall

/-! Both children have all the invariants of an entry call.
The second call has the actual returned base as its base group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call
variable (C : Call V a b O)

structure Split (C : Call V a b O) where
  ready : C.Ready
  full : C.A.Full
  Q : Type u
  [qg : Group Q]
  [qf : Finite Q]
  q : C.H →* Q
  L : C.D.LayerQuotient q

attribute [instance] Split.qg Split.qf

def divide (ready : C.Ready) (full : C.A.Full) : C.Split :=
  letI := C.D.normal C.moves
  ⟨ready,full,C.H ⧸ C.D.denominator,QuotientGroup.mk' _,C.D.quotient C.moves⟩

namespace Split
variable {C} (s : C.Split)

def top : Call V a b O where
  K := upper C.K
  old := (QuotientGroup.mk'_surjective (layer C.K V.zero)).subsingleton
  A := C.A.coarse (π C.K)
  keep := C.keep.project (prime C.K) _ (fun i => ker i) s.full
  G := C.G
  H := s.Q
  σ := C.σ
  proj := s.L.base
  D := s.L.coarse
  B := s.L.tests C.B
  moves := s.L.motion C.moves
  localRows := s.L.local_rows C.B C.localRows
  bound := C.bound.coarse
  enough := C.enough

theorem ready_top : s.top.Ready := s.L.model C.B s.ready

def bottom (r : C.H) (ok : s.top.ok (s.q r)) : Call V a b O where
  K := lower C.K
  A := C.A.region (incl C.K)
  keep := C.keep.restrict _ (fun _ => Subtype.val_injective)
  G := s.L.result C.B
  H := s.L.preimage C.B
  σ := C.σ.comp (s.L.base.restrict (s.L.result C.B))
  proj := Extension.LayerQuotient.finerBase s.q _
  D := s.L.fine _
  B := s.L.fineTests C.B r
  moves := s.L.motion_fine _ C.moves
  localRows := (s.L.model_fine C.B r C.localRows ok).local_rows
  bound := C.bound.fine C.keep C.enough s.full (s.L.model C.B s.ready).true_kernel
  enough := C.enough

theorem ready_bottom (r : C.H) (ok : s.top.ok (s.q r)) : (s.bottom r ok).Ready :=
  s.L.model_fine C.B r C.localRows ok

theorem solutions (r : C.H) (ok : s.top.ok (s.q r)) (g : C.H) :
    C.ok g ↔ ∃ x : (s.L.preimage C.B), r*x.val = g ∧ (s.bottom r ok).ok x :=
  s.L.solution_fine C.B r ok g

theorem no_top (none : ¬∃ x, s.top.ok x) : ¬∃ g, C.ok g :=
  fun ⟨g,h⟩ => none ⟨_,s.L.retain C.B g h⟩

end Split
end Call
end QIso.Glue.Family
