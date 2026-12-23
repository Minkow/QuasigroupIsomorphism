import Quasigroup.IndexBoardBoard

/-! The degree never increases. Compute a table on the quotient only below the current degree and only if a subsequent step can use the smaller table. -/
set_option autoImplicit false
namespace QIso.IndexBoard
open Short Schreier Shifts FlagScan VectorModel
universe u
variable {G : Type u} [Group G] {S T : List G} {N : Subgroup G} {m : ℕ}
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (gen : groupOf S = ⊤) (list : groupOf T = N) (small : Small ⊤ N m)
set_option maxHeartbeats 750000
variable (A : Stage G) (fix : A.board.Fixed N) (f : (A.board.X → ℕ) → G → Bool)
    (good : f = A.equal)

structure Copy (A : Stage G) (N : Subgroup G) where
  B : Stage G
  fixed : B.board.Fixed N
  size : B.board.degree ≤ A.board.degree
  agree : ∀ g, B.board.Match g ↔ A.board.Match g
  test : (B.board.X → ℕ) → G → Bool
  good : test = B.equal

def keep : Copy A N := ⟨A,fix,le_rfl,fun _ => Iff.rfl,f,good⟩

def replace [N.Normal] (save : m ≤ A.order.entries.length) : Copy A N := by
  let B := build ok gen list small A fix f good
  refine ⟨B,fixed ok gen list small A fix f good,?_,
    equivalent ok gen list small A fix f good,B.equal,rfl⟩
  rw [Deck.size,←Nat.card_eq_fintype_card] at save
  exact (bounded ok gen list small A fix f good).trans save

def choose [N.Normal] (depth : ℕ) : Copy A N :=
  if p : 0 < depth ∧ m < A.order.entries.length then
    replace ok gen list small A fix f good p.2.le
  else keep A fix f good

theorem saves [N.Normal] (depth : ℕ) (p : 0 < depth) (e : m < A.board.degree) :
    (choose ok gen list small A fix f good depth).B.board.degree = N.index := by
  unfold choose
  have r : m < A.order.entries.length := by rw [Deck.size,←Nat.card_eq_fintype_card]; exact e
  rw [dif_pos ⟨p,r⟩]
  exact exact_degree ok gen list small A fix f good

end QIso.IndexBoard

