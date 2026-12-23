import Quasigroup.LineProjection

/-! One given pair of crossing points accounts for at most one original
direction, including when its two representatives were read separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe w
variable {X : Type w} [DecidableEq X] {R : Rank X}
    {S : Finset X} {a b x y z t u v : X} {T : List X} {l h r n : ℕ}

theorem unique_crossing (first : R.Interior S x y a) (second : R.Interior S x y b)
    (fresh : R.Adds (insert x (insert y S)) T)
    (away : ¬R.Has (insert x (insert y (T.toFinset ∪ S))) u)
    (left : R.Has (insert u (insert v (T.toFinset ∪ S))) a)
    (right : R.Has (insert u (insert v (T.toFinset ∪ S))) b) :
    R.Link S a b := by
  by_contra ne
  have pair : R.Apart S a b := ⟨first.third,fun e => ne (parallel_of_dep e second.third).symm.toLink⟩
  let B := T.toFinset ∪ S
  have both : R.Apart B a b :=
    pair.adds fresh (R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _)))
      first.on second.on
  have sub : R.Spans (insert u (insert v B)) (insert b (insert a B)) :=
    ((R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _))).with_point left).with_point right
  have reverse := sub.turn (by
    rw [both.rank]
    have := R.one_more B v
    have := R.one_more (insert v B) u
    omega)
  have e : insert x (insert y S) ⊆ insert x (insert y B) :=
    insert_subset_insert _ (insert_subset_insert _ subset_union_right)
  have inc : R.Spans (insert x (insert y B)) (insert b (insert a B)) :=
    ((R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _))).with_point
      (first.on.up e)).with_point (second.on.up e)
  exact away ((reverse _ (mem_insert_self _ _)).replace inc)

namespace Scene
variable [Fintype X] (D : R.Scene h r n)
    {u v : Fin l → X} {a b : R.Code h r}

def Marked (D : R.Scene h r n) (S : Finset X) (u v : X) (c : R.Code h r) :=
  D.joint.Has ((insert u (insert v S)).image D.point) c

theorem disambiguate (fit : S.card+T.length+2 < n) (F : R.Fork S x y t T u v)
    (first : D.joint.Interior (S.image D.point) (D.point x) (D.point y) a)
    (second : D.joint.Interior (S.image D.point) (D.point x) (D.point y) b)
    (i j : Fin l)
    (left : D.Marked (T.toFinset ∪ S) (u i) (v j) a)
    (right : D.Marked (T.toFinset ∪ S) (u i) (v j) b) :
    D.joint.Link (S.image D.point) a b := by
  have sub := insert_subset_insert x (insert_subset_insert y (subset_insert t S))
  have size : (insert x (insert y (T.toFinset ∪ S))).card < n := by
    have := card_insert_le x (insert y (T.toFinset ∪ S))
    have := card_insert_le y (T.toFinset ∪ S)
    have := card_union_le T.toFinset S
    have := T.toFinset_card_le
    omega
  have keep : (insert x (insert y S)).card + T.length ≤ n := by
    have := card_insert_le x (insert y S)
    have := card_insert_le y S
    omega
  have fresh := D.original_adds keep (F.fresh.weaken sub)
  have away := mt (D.supply.original_has size (u i)).mp (F.away i)
  have eq : (T.map D.point).toFinset = T.toFinset.image D.point := by ext; simp
  simp only [Marked,image_insert,image_union] at left right
  simp only [image_insert,image_union] at fresh away
  apply unique_crossing first second fresh (u := D.point (u i)) (v := D.point (v j))
  · rwa [eq]
  · rwa [eq]
  · rwa [eq]

end Scene
end QIso.Geometry.Rank
