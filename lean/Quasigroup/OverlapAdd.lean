import Quasigroup.IndependentSum

/-! A parallel sum follows by cancellation after one displacement.
Only additions of nonparallel vectors and of zero are compared. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Patch
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {F G : Patch B}
    {x y t : F.V} {x' y' z' t' : G.V} {d e : X}

theorem Ray.sum_same (hx : F.Ray d x) (hy : F.Ray d y) (ne : x+y ≠ 0) :
    F.Ray d (x+y) := by
  obtain ⟨u,e⟩ := hx.proportional hy
  exact hx.transport ⟨1+u,by rw [add_smul,one_smul,e]⟩ ne

namespace Lift

theorem parallel_sum (p : F.Lift G x x') (q : F.Lift G y y') (s : F.Lift G (x+y) z')
    (hx : F.Ray d x) (hy : F.Ray d y) : x'+y' = z' := by
  obtain ⟨w,hw,ne⟩ : ∃ w ∈ B.fixed, d ≠ w := by
    by_cases e : d = B.a
    · exact ⟨B.b,B.second,by rw [e]; exact B.ab⟩
    exact ⟨B.a,B.first,e⟩
  obtain ⟨v,v',hv,_,m⟩ := common F G hw
  obtain ⟨u',u⟩ := q.sum_exists m
  obtain ⟨r',r⟩ := s.sum_exists m
  have e := q.independent_sum m u hy hv ne
  have a := s.weak_sum m r (by
    intro i j hi hj
    rw [hi.same (hx.sum_same hy hi.ne),hj.same hv]
    exact ne)
  rw [add_assoc] at r
  obtain ⟨l,hl⟩ := F.ray_of_ne (hy.independent hv ne).sum_ne
  have dl : d ≠ l := fun g => (hy.sum_mark hv hl ne).first (B.N.member (by simp [g]))
  have b := p.independent_sum u r hx hl dl
  apply add_right_cancel (b := v')
  rw [add_assoc,e,b,a]

theorem compare (p : F.Lift G x x') (q : F.Lift G y y') (s : F.Lift G (x+y) z') :
    x'+y' = z' := by
  by_cases e : ∃ d, F.Ray d x ∧ F.Ray d y
  · obtain ⟨_,a,b⟩ := e
    exact p.parallel_sum q s a b
  exact p.weak_sum q s (fun i j a b g => e ⟨i,a,g.symm ▸ b⟩)

theorem add (p : F.Lift G x x') (q : F.Lift G y y') : F.Lift G (x+y) (x'+y') := by
  obtain ⟨v,s⟩ := p.sum_exists q
  rwa [p.compare q s]

theorem neg (p : F.Lift G x x') : F.Lift G (-x) (-x') := by
  by_cases e : x = 0
  · subst x
    rw [p.zero_left,neg_zero,neg_zero]
    exact zero _ _
  obtain ⟨d,h⟩ := F.ray_of_ne e
  have g : F.Ray d (-x) := by simpa using h.scale (neg_ne_zero.mpr one_ne_zero : -(1:F.K) ≠ 0)
  obtain ⟨v,res⟩ := make g (p.read h).1.mem
  have e' := p.compare res (z' := 0) (by rw [add_neg_cancel]; exact zero _ _)
  rwa [← eq_neg_of_add_eq_zero_right e']

theorem sub (p : F.Lift G x x') (q : F.Lift G y y') : F.Lift G (x-y) (x'-y') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact p.add q.neg

theorem nsmul (p : F.Lift G x x') (n : ℕ) : F.Lift G (n • x) (n • x') := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero _ _
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add p

end Lift
end QIso.Projective.Patch
