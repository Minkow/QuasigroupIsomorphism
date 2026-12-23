import Quasigroup.IndexBoardInk
import Quasigroup.VectorModelCache

/-! Materialize both columns before further processing. The new action is ordinary left multiplication on cosets. Its degree is the index, even for empty input colorings. -/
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

def build : Stage G :=
  let B := enumerate ok gen list small
  let a := ink A fix f good A.board.source
  let b := ink A fix f good A.board.target
  let s := store B a
  let t := store B b
  ⟨⟨G ⧸ N,finite B,inferInstance,fetch B a s,fetch B b t⟩,B⟩

theorem equivalent (g : G) : (build ok gen list small A fix f good).board.Match g ↔
    A.board.Match g := by
  unfold Board.Match build
  dsimp only
  rw [fetch_eq,fetch_eq]
  exact match_iff A fix f good g

theorem exact_degree : (build ok gen list small A fix f good).board.degree = N.index :=
  N.index_eq_card.symm

theorem bounded : (build ok gen list small A fix f good).board.degree ≤ m := by
  letI := finite (enumerate ok gen list small)
  change Nat.card (G ⧸ N) ≤ m
  rw [Nat.card_eq_fintype_card,←Deck.size (enumerate ok gen list small)]
  exact length ok gen list small

theorem fixed [N.Normal] : (build ok gen list small A fix f good).board.Fixed N := by
  intro g m x
  change G ⧸ N at x
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk (g*t) : G ⧸ N) = QuotientGroup.mk t
  symm
  apply QuotientGroup.eq.mpr
  simpa only [inv_inv,mul_assoc] using (inferInstance : N.Normal).conj_mem g m t⁻¹

end QIso.IndexBoard

