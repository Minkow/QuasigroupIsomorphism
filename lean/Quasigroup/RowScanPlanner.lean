import Quasigroup.RowScanSecond

/-! The remaining local program uses only generators and the decoded scalar table. Normality and primitive irreducibility supply the simplicity and endomorphism statements for the proof. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000
open FlagScan Finest

structure Planner (p : ℕ) [Fact p.Prime] where
  run : ∀ (Q : Problem.{u,u,u} p) (N : Subgroup Q.Marginal)
    (S : List N), groupOf S = ⊤ → CyclicField.Data N Q.X → Gate N
  valid : ∀ (Q : Problem.{u,u,u} p) (N : Subgroup Q.Marginal)
    (S : List N) (g : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (T : Realization N), Nonempty T.Split → 19 ≤ T.rank → D.rank = T.rank →
    Nonempty (CyclicField.Data.Model D T.E.U T.K T.E.act) →
    ∃ C : Trim.Choice T, ∀ y, (run Q N S g D).test y = true ↔ y ∈ C.S.domain

variable (P : Planner.{u} p)

def applyTo (l : ℕ) : Builder F l := fun i => P.run (F.Q i) (Row F l i)

omit [Finite W] [Fintype I] in
theorem sound (l : ℕ) : Sound F (applyTo F P l) := by
  intro i S g D T r h a
  haveI : (Row F l i).Normal := ⟨fun y hy x => Cut.normal _ _ x (mem_top _) y hy⟩
  exact P.valid _ _ S g D T (T.reading (F.irr i) (F.prim i) (by omega)) r h a


end QIso.RowScan

