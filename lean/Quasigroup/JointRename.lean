import Quasigroup.CodeRename

/-! Relabelling commutes with the joint reading, including the
truncation on sets longer than the reading window. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y} {h r n : ℕ}

theorem short_subset (R : Rank X) (S : Finset X) (cap : R.r S ≤ n) :
    ∃ T ⊆ S, T.card ≤ n ∧ R.r T = R.r S := by
  obtain ⟨V,len,e,sub⟩ := R.choose_list S ∅ (R.r S) (by simp)
  exact ⟨V.toFinset,sub,V.toFinset_card_le.trans (len.le.trans cap),by simpa [Adds,len] using e⟩

theorem rank_determined (e : X ≃ Y) (a : ∀ S, R.r S ≤ n) (b : ∀ S, N.r S ≤ n)
    (agree : ∀ S : Finset X, S.card ≤ n → R.r S = N.r (S.image e)) (S : Finset X) :
    R.r S = N.r (S.image e) := by
  apply le_antisymm
  · obtain ⟨T,h,j,k⟩ := R.short_subset S (a S)
    exact k.ge.trans ((agree T j).le.trans (N.mono (image_mono _ h)))
  obtain ⟨T,h,j,k⟩ := N.short_subset _ (b (S.image e))
  have sub := image_mono e.symm h
  have p := agree (T.image e.symm) (card_image_le.trans j)
  simp [image_image] at sub p
  exact k.ge.trans (p.ge.trans (R.mono sub))

namespace Rename
variable [Fintype X] [Fintype Y] (u : R.Rename N)
    (H : R.Supply h r n) (J : N.Supply h r n)

theorem short (S : Finset (R.Code h r)) (small : S.card ≤ n) :
    H.joint.r S = J.joint.r (S.image (u.codes h r)) := by
  obtain ⟨l,f,len,F⟩ := H.exists_reading (small.trans (Nat.le_succ _))
  rw [H.read small len F,J.read (card_image_le.trans small)
    (by rw [List.length_map]; exact len) (u.realized F)]
  exact u.realized_rank _ _ _

def joint : H.joint.Rename J.joint where
  e := u.codes h r
  rank := rank_determined _ H.local_rank.closure.trunc J.local_rank.closure.trunc (u.short H J)

theorem point (x : X) : (u.joint H J).e (H.point x) = J.point (u.e x) := by
  change u.push (original R h H.support x) = original N h J.support (u.e x)
  simp [push,original]

end Rename
end QIso.Geometry.Rank
