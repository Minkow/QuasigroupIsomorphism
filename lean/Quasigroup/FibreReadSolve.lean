import Quasigroup.FibreReadTrack

/-! A comparison with specified action uses a single multiplicative closure calculation. Its cost depends on the order bound and not on the number of lifts of that action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Fintype β] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
variable (P : Table α) (Q : Table β) (w : Follow.Ink δ) (i : α → δ) (j : β → δ)
    (X : Set α) (ρ : G →* Perm ↥X) (e : α ≃ β) (L : List G)

structure Answer (p : G → Prop) (m n c : ℕ) (ε : ℝ) where
  state : State G
  correct : (reply state).Correct p
  spent : ℕ
  paid : (spent:ℝ) ≤ m * NameBoard.budget n c ε

def solve (A : Access G n c ε) (m : Room α n) (full : groupOf L = ⊤) :
    Answer (Reads P Q w i j X ρ e) (n+3) n c ε := by
  let t := track X ρ L
  have cap := m.square ε ((m.slice X).trans (Nat.le_add_right _ (n^2)))
  have h : Nat.card β ≤ n := (Nat.card_congr e.symm).trans_le m.size
  let r := t.solve P Q A m (inRow X) (outRow X e) cap h (sourceTag w ∘ i) (targetTag w ∘ j)
  refine ⟨r.data.out,?_,r.spent,r.le⟩
  intro g
  refine Iff.trans ?_ ((t.result P Q A m (inRow X) (outRow X e) cap h
    (sourceTag w ∘ i) (targetTag w ∘ j) e g).trans
    (reads P Q w i j X ρ e L g)).symm
  rw [full,and_iff_right (Subgroup.mem_top _)]

end QIso.FibreRead

