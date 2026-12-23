import Quasigroup.SLRotations

/-! Sizes three and four partition every natural rank at least
nine into at least three nonempty blocks. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest.Standard
universe u
variable {N : Type u} [Fintype N]

abbrev Index (a b : ℕ) := Fin a ⊕ Fin b
def sizes (a b : ℕ) : Index a b → Shape :=
  Sum.elim (fun _ => .triple) (fun _ => .four)

theorem count (a b : ℕ) : Fintype.card (Sigma (letters (sizes a b))) = 3*a+4*b := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  simp [sizes,letters,Shape.size,Nat.mul_comm]

theorem partition (rank : 9 ≤ Fintype.card N) :
    ∃ a b, 3 ≤ Fintype.card (Index a b) ∧ Nonempty (N ≃ Sigma (letters (sizes a b))) := by
  obtain ⟨a,b,e,_⟩ := BlockTest.partition (le_trans (by decide : 6 ≤ 9) rank)
  refine ⟨a,b,?_,⟨Fintype.equivOfCardEq (e.trans (count a b).symm)⟩⟩
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

end QIso.BlockTest.Standard
