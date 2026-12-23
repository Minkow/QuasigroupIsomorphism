import Quasigroup.NameRoundsObserve
import Quasigroup.NameRoundsNext
import Quasigroup.NameRoundsInitial

/-! Every matched pair of final names induces a transported row in the next family. Surjectivity of both final quotient maps supplies the two coverage directions. -/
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
variable [Add V] [Add W] {d : A.Names ≃ B.Names} {g : V ≃+ W}

variable {f : Index A j ≃ Index B j}

theorem later_move (m : Match A B d g) (h : Follows d f)
    {x : α} {y : β} (r : d (A.name x) = B.name y) :
    Move (change f) ((later A j).row (label A (j+1) x))
      ((later B j).row (label B (j+1) y)) := by
  rintro (i|⟨s,i,k⟩)
  · refine (was A j x i).trans (Iff.trans ?_ (was B j y (f i)).symm)
    rw [← h x y r,f.injective.eq_iff]
  exact (witness A j x (s,i,k)).trans
    ((exchange m h r s i k).trans (witness B j y (s,f i,f k)).symm)

omit [Add V] [Add W] in
theorem preserves {X Y : Type u} (d : A.Names ≃ B.Names)
    (U : Rows (Index A j) X) (T : Rows (Index B j) Y) (e : X ≃ Y)
    (m : ∀ x y, d (A.name x) = B.name y →
      Move e (U.row (label A j x)) (T.row (label B j y))) :
    U.Preserves T e := by
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
    obtain ⟨y,h⟩ := Quotient.mk_surjective (d (A.name x))
    exact ⟨_,m x y h.symm⟩
  intro k
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective k
  obtain ⟨x,h⟩ := Quotient.mk_surjective (d.symm (B.name y))
  exact ⟨_,m x y (d.apply_eq_iff_eq_symm_apply.mpr h)⟩

end QIso.NameRounds

