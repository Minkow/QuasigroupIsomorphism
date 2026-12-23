import Quasigroup.TerminalScanTerminal
import Quasigroup.MarotiShared

/-! Polynomial left recursion and the logarithmic output bound. The cost of an individual right-factor call is additional. -/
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

include ok in
theorem work [IsSolvable (G ⧸ D)] (good : p.Ready fix m) {c : ℕ}
    (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    let a := p.run fix O gen m (member := member)
    a.nodes ≤ B.degree^(Factors.Common.exponent c+2) ∧
    a.leaves ≤ B.degree^(Factors.Common.exponent c+1) := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  have e := (p.data fix O gen).work m O.all good ok 1 S B.source B.target
    size.price (Factors.PrimeBridge.linear law) Factors.Common.exponent_room
  have eq : O.entries.toFinset.card = B.degree := by
    rw [List.toFinset_card_of_nodup O.once,O.size,Board.degree,Nat.card_eq_fintype_card]
  rw [eq] at e
  exact e

include ok in
theorem tiny [Finite G] {g : G} {U : List G}
    (yes : (p.run fix O gen m (member := member)).state = some (g,U)) :
    2^U.length ≤ Nat.card G := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  exact (p.data fix O gen).compress m ok 1 S B.source B.target O.entries yes

end Section

end QIso.TerminalScan

