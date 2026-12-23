import Quasigroup.AxisRankOverlap

/-! A coprime-order automorphism has no nonzero fixed element in the image of its difference. The argument also works on groups with elements of higher prime-power order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisRank
open Finset
universe u v w
variable {M : Type v} [AddCommGroup M] {I : Type u}
local notation "End" => AddMonoid.End
variable (D : I → End M)
set_option maxHeartbeats 870000

open Cross
variable {U : End M} {q : ℕ}

theorem clear (per : U^q = 1) (cop : q.Coprime (Nat.card M)) :
    ∀ x ∈ (U-1).range, (U-1) x = 0 → x = 0 := by
  rintro _ ⟨y,rfl⟩ e
  let x := (U-1) y
  have f : U x = x := sub_eq_zero.mp e
  have g : U y = y+x := by
    change U y = y+(U y-y)
    abel
  have r (i : ℕ) : (U^i) y = y + i • x := by
    induction i with
    | zero => rw [pow_zero,AddMonoid.End.one_apply,zero_smul,add_zero]
    | succ i ih =>
      rw [pow_succ']
      change U ((U^i) y) = _
      rw [ih,map_add,map_nsmul,f,g,add_smul,one_smul]
      abel
  have h := r q
  rw [per,AddMonoid.End.one_apply] at h
  exact coprime_zero cop (add_left_cancel (h.symm.trans (add_zero y).symm)) card_nsmul_eq_zero'

def moved (U : End M) := Nat.card (U-1).range

theorem cubic {X : I → End M} (comm : ∀ i j, Commute (X i) (X j))
    (per : ∀ i, X i ^ q = 1) (cop : q.Coprime (Nat.card M))
    (test : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (X i-1)*(X j-1)*(X k-1) = 0) :
    Cubic (fun i => X i-1) :=
  ⟨fun i j => ((comm i j).sub_left (Commute.one_left _)).sub_right (Commute.one_right _),
    fun i => clear (per i) cop,test⟩

end QIso.AxisRank

