import Quasigroup.UniqueCrossing

/-! The projection argument for (F11). The pair labels are fixed before
the point is refreshed. A fresh list need only avoid the common reference
set. The number of pairs never enters the support budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe w
variable {X : Type w} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {S : Finset X} {x y t : X} {T : List X} {c : R.Code h r}
    {u v : Fin D.l → X}

def marks (D : R.Scene h r n) (S : Finset X) (u v : Fin D.l → X) (c : R.Code h r) :=
  univ.filter fun p : Fin D.l × Fin D.l => D.Marked S (u p.1) (v p.2) c

theorem many_marks (size : S.card ≤ 2*h+1) (len : T.length ≤ 2*h)
    (fit : S.card + T.length + 2 < n) (F : R.Fork S x y t T u v)
    (inside : D.joint.Interior (S.image D.point) (D.point x) (D.point y) c) :
    D.l ≤ 2*(D.marks (T.toFinset ∪ S) u v c).card := by
  obtain ⟨_,lo,vol,_⟩ := D.basic_bounds
  have cap : (reference S x y t T).card ≤ volume h r n :=
    (reference_size _ _ _ _ _).trans (by omega)
  have nz := fun h => inside.third (Rank.Has.up (S := ∅) h (empty_subset _))
  obtain ⟨d,add,read⟩ := D.reader cap nz
  have src : insert x (insert y S) ⊆ reference S x y t T :=
    (insert_subset_insert x (insert_subset_insert y (subset_insert t S))).trans subset_union_right
  have z := D.read_interior (by omega) src read inside
  obtain ⟨tri,cz,xt,yt⟩ := F.tri.projected (F.fresh.merge add).swap F.left F.right z
  let B := d.U.toFinset ∪ (T.toFinset ∪ S)
  have budget : B.card + 1 ≤ D.K := by
    have := card_union_le d.U.toFinset (T.toFinset ∪ S)
    have := card_union_le T.toFinset S
    have := T.toFinset_card_le
    have := d.U.toFinset_card_le
    have := d.length
    have := D.steps
    unfold B
    omega
  obtain ⟨hu,hv,upper⟩ := tri.common cz xt yt D.narrow budget
  apply (coincidences hu hv upper).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  rintro ⟨i,j⟩ h
  have cross := tri.crossed (xt.inner i) (yt.inner j) cz (direction_iff.mp (mem_filter.mp h).2)
  have small : (insert (u i) (insert (v j) (T.toFinset ∪ S))).card < n := by
    have := card_insert_le (u i) (insert (v j) (T.toFinset ∪ S))
    have := card_insert_le (v j) (T.toFinset ∪ S)
    have := card_union_le T.toFinset S
    have := T.toFinset_card_le
    omega
  exact mem_filter.mpr ⟨mem_univ _,(read _ small (F.supports i j)).mpr
    (by rw [union_insert,union_insert]; exact cross.on)⟩

theorem crossing_count (size : S.card ≤ 2*h+1) (len : T.length ≤ 2*h)
    (fit : S.card + T.length + 2 < n) (F : R.Fork S x y t T u v)
    (Z : Finset (R.Code h r))
    (inner : ∀ c ∈ Z, D.joint.Interior (S.image D.point) (D.point x) (D.point y) c)
    (inj : Set.InjOn (D.joint.direction (S.image D.point)) ↑Z) :
    Z.card ≤ 2*D.l := by
  have atMost (p : Fin D.l × Fin D.l) (_ : p ∈ univ) :
      (Z.filter fun c => p ∈ D.marks (T.toFinset ∪ S) u v c).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ia,e⟩ := mem_filter.mp ha
    obtain ⟨ib,g⟩ := mem_filter.mp hb
    apply inj ia ib
    exact direction_iff.mpr (D.disambiguate fit F (inner a ia) (inner b ib)
      p.1 p.2 (mem_filter.mp e).2 (mem_filter.mp g).2)
  have bound := double_count Z univ (D.marks (T.toFinset ∪ S) u v) (fun _ _ => subset_univ _)
    (fun c hc => D.many_marks size len fit F (inner _ hc)) atMost
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,mul_one] at bound
  exact Nat.le_of_mul_le_mul_left (bound.trans_eq (by ring)) D.positive

theorem completed_line (size : S.card ≤ 2*h+1) (fit : 4*h+4 ≤ n) (pair : R.Apart S x y)
    (Z : Finset (R.Code h r))
    (inner : ∀ c ∈ Z, D.joint.Interior (S.image D.point) (D.point x) (D.point y) c)
    (inj : Set.InjOn (D.joint.direction (S.image D.point)) ↑Z) :
    Z.card ≤ 2*D.l := by
  obtain ⟨t,T,u,v,len,F⟩ := D.fork size pair
  exact D.crossing_count size len (by omega) F Z inner inj

end QIso.Geometry.Rank.Scene
