import Quasigroup.ParameterBits

/-! The stabilized rule and the three numerical scene parameters are fixed externally. Under these conditions, the first two entries of a ticket determine the entire completion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Parameters
universe u v w t
variable {α : Type u} {β : Type w} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {Ω Γ : Type v} [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
  {A : Finset Ω} {B : Finset Γ} {s k h C M : ℕ}
  {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M} {vy : VeblenYoung.{v}}

namespace Completion

omit [Fintype Ω] in
theorem stable_unique {D E : Stable A s} (e : D.F = E.F) : D = E := by
  cases D
  cases E
  rw [Stable.mk.injEq]
  exact e

omit [Fintype Ω] in
theorem rows_unique {D : Stable A s} {U Z : OrbitRows P D C M}
    (a : U.index = Z.index) (b : U.root = Z.root) : U = Z := by
  cases U
  cases Z
  rw [OrbitRows.mk.injEq]
  exact ⟨a,b⟩

theorem scene_unique {X : Type v} [DecidableEq X] [Fintype X] {R : Rank X}
    {r n : ℕ} {U Z : R.Scene h r n}
    (a : U.K = Z.K) (b : U.M = Z.M) (c : U.l = Z.l) : U = Z := by
  cases U
  cases Z
  rw [Scene.mk.injEq]
  exact ⟨a,b,c⟩

def trace (U : Completion G A s k h) :=
  (U.start,U.B.toList.map (U.D.inject k U.start),U.F.K,U.F.M,U.F.l)

theorem trace_unique {U Z : Completion G A s k h} (fixed : U.other = Z.other)
    (e : U.trace = Z.trace) : U = Z := by
  have d := stable_unique (U.computed.trans (by rw [fixed,Z.computed]))
  cases U with
  | mk D o rd X xi xr x S _ _ L =>
  cases Z with
  | mk E b re Y yi yr y T _ _ N =>
  change D = E at d
  subst E
  change o = b at fixed
  subst b
  have a := rows_unique (xi.trans yi.symm) (xr.trans yr.symm)
  subst Y
  simp only [trace,Prod.mk.injEq] at e
  obtain ⟨rfl,p,v,f,j⟩ := e
  have equal := Parameters.series (D.inject k x) p
  subst T
  have same := scene_unique v f j
  subst N
  rfl

end Completion

end QIso.Geometry

