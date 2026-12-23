import Quasigroup.AxisLetterGrid

/-! The packed matching letter is exactly the sign or the order-three rotation at the specified two coordinates. The final summand may be zero-dimensional. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisLetter
open Matrix AxisFrame Cross
universe u v w
variable {I N J : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] {K : Type v} [Field K]
    {l q p m a b r : ℕ} [Fact l.Prime] [CharP K l]
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 220000

open SliceLift Planes.PlanarSL
variable (K) {k : ℕ} (x : Fin r) (i : Fin 3)

theorem plane_inside :
    Inside (Set.range (plane x i k))
      (SliceLift.grid K l r k (letters (ZMod l) l x i)) := by
  intro a b z
  obtain ⟨j,⟨u,s⟩,⟨v,t⟩,rfl,rfl,h⟩ := read K z
  by_cases e : j = i
  · subst j
    rw [letters,planeLetter,Pi.mulSingle_eq_same] at h
    have ok := single_inside (turn (ZMod l) l) (Or.inl rfl : x = x ∨ x = x) _ _ h
    have a : s = x := Or.elim ok.1 id id
    have b : t = x := Or.elim ok.2 id id
    subst s; subst t
    exact ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  rw [letters,planeLetter,Pi.mulSingle_eq_of_ne e,off,SpecialLinearGroup.coe_one,sub_self] at h
  exact (h rfl).elim

theorem plane_eq :
    extend K l (plane x i k) (turn (ZMod l) l) =
      SliceLift.grid K l r k (letters (ZMod l) l x i) := by
  apply identify _ _ _ (plane_inside K x i)
  intro u v
  change (SliceLift.grid K l r k (letters (ZMod l) l x i)).val
    (.inl ((u,x),i)) (.inl ((v,x),i)) = _
  rw [SliceLift.entry,letters,planeLetter,Pi.mulSingle_eq_same,entries,if_pos rfl,if_pos rfl]

end QIso.AxisLetter

