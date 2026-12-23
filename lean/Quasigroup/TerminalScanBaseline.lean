import Quasigroup.TerminalScanTerminal
import Quasigroup.CoupledDirect

/-! A runnable terminal solver. The reference routine on the right is exact for arbitrary factors. Its cost is kept separate. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
open Schreier Glue FlagScan
namespace Section
variable (p : Section D π back) (fix : B.Fixed (D ⊓ π.ker)) (O : Deck B.X)
    {S : List G} (gen : groupOf S = ⊤)
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (m : Coupled.Methods G C B.X ℕ)
variable {X : Type v} {Y : Type w} [MulAction C X] [MulAction G Y] [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {n k : ℕ} {U : List X} {V : List Y}
    (sx : Nat.card X ≤ n) (sy : Nat.card Y ≤ k)
    (bc : Sims.Base (⊤ : Subgroup C) U) (bg : Sims.Base (⊤ : Subgroup G) V)

def baseline : B.Answer := by
  letI := O.dec
  letI := p.right fix
  exact p.answer fix O gen (Sims.decides sy bg) (Coupled.direct (A := ℕ) π U V n k O.entries)
    (Coupled.reference π U V n k sx sy bc bg O.all)

def colors (solve : List C → (B.X → Option ℕ) → (B.X → Option ℕ) → State C)
    (good : letI := p.right fix
            ∀ S a b, (reply (solve S a b)).Correct
              (fun g => g ∈ groupOf S ∧ ∀ y, a y = b (g • y))) : B.Answer := by
  letI := p.right fix
  exact p.answer fix O gen (Sims.decides sy bg) (Coupled.withBases π U V n k solve)
    (Coupled.based π U V n k sx sy bc bg solve good)

end Section

end QIso.TerminalScan

