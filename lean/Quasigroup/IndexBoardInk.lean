import Quasigroup.IndexBoardDeck

/-! Record the source stabilizer and the transporter on the same quotient. Matching at the identity forces the original test. Conversely a match shifts the whole first column onto the second. -/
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

include fix in
theorem same {x y : G} (h : x⁻¹*y ∈ N) (a : A.board.X) : x • a = y • a := by
  have p := congrArg (fun z => x • z) (fix _ h a)
  simpa only [←mul_smul,mul_inv_cancel_left] using p.symm

def ink (h : A.board.X → ℕ) : G ⧸ N → ℕ :=
  Quotient.lift (fun x => if f h x then 1 else 0) (by
    intro x y e
    apply if_congr _ rfl rfl
    rw [good,A.equal_iff,A.equal_iff]
    exact forall_congr' fun a => by rw [same A fix ((QuotientGroup.leftRel_apply.mp e)) a])

include good fix

theorem mark (h : A.board.X → ℕ) (g : G) :
    ink A fix f good h (QuotientGroup.mk g) = 1 ↔ ∀ x, A.board.source x = h (g • x) := by
  change (if f h g then (1:ℕ) else 0) = 1 ↔ _
  simp [good,A.equal_iff]

theorem match_iff (g : G) :
    (∀ z : G ⧸ N, ink A fix f good A.board.source z = ink A fix f good A.board.target (g • z)) ↔
    A.board.Match g := by
  constructor
  · intro e
    have a := (mark A fix f good A.board.source 1).mpr (fun x => by rw [one_smul])
    rw [e] at a
    change ink A fix f good A.board.target (QuotientGroup.mk (g*1)) = 1 at a
    rw [mul_one] at a
    exact (mark A fix f good A.board.target g).mp a
  · intro h z
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
    change (if f A.board.source y then (1:ℕ) else 0) = if f A.board.target (g*y) then 1 else 0
    apply if_congr _ rfl rfl
    rw [good,A.equal_iff,A.equal_iff]
    exact forall_congr' fun a => by rw [mul_smul,← h]

end QIso.IndexBoard

