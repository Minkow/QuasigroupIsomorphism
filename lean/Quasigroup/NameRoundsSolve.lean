import Quasigroup.NameRoundsAnswer

/-! Solve a complete profile comparison from an additive seed and source generators. There is one final exact board call, even when the seed was not itself compatible. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)
open Carry NameBoard KnownBoard Clifford
variable [Fintype V] [Fintype W] {l : List Axis.{u}}
    (a : NameBoard.Model (AddAut V) l n) (w : NameBoard.Ready n c ε)
    (law : Laws.{u} c) (h : Bounds A B n)
    (S : List (AddAut V)) (gen : groupOf S = ⊤)

variable [Nonempty V]

def test : Final A B t n → Bill (Answer A B t n) 1 n c ε
  | .dead bad => Bill.unit (.no bad)
  | .live _ r => Bill.ofResponse ((board A B t r).paint a w law (h.board ε)
      (color A) (color B)) (result A B t r)

def solve (equal : Fintype.card α = Fintype.card β) :
    Bill (Answer A B t n) (Fintype.card α + 2) n c ε :=
  let p := loop A B t a w law h S gen (Fintype.card α)
  p.attach fun u => test A B t a w law h (promote A B t rfl equal u)

theorem price (equal : Fintype.card α = Fintype.card β) :
    ((solve A B t a w law h S gen equal).spent:ℝ) ≤ ((n:ℝ)+2)*NameBoard.budget n c ε := by
  refine (solve A B t a w law h S gen equal).le.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by unfold NameBoard.budget; positivity)
  exact_mod_cast Nat.add_le_add_right h.source 2

end QIso.NameRounds

