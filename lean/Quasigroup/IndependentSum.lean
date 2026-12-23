import Quasigroup.RayLift

/-! Uniqueness of the oriented sum when the input directions differ.
At most four independent frame points are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Patch.Lift
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {F G : Patch B}
    {x y t : F.V} {x' y' z' t' : G.V} {d e u w : X}

theorem independent_sum (p : F.Lift G x x') (q : F.Lift G y y') (s : F.Lift G (x+y) z')
    (hx : F.Ray d x) (hy : F.Ray e y) (ne : d ≠ e) : x'+y' = z' := by
  obtain ⟨w,hw,out,fresh⟩ := B.fresh d e
  obtain ⟨a,b,ha,hb,m⟩ := common F G hw
  have ad := p.raise_origin hx ha m (fresh _ (B.N.member (mem_insert_self _ _)))
  have ae := q.raise_origin hy ha m (fresh _ (B.N.member (mem_insert_of_mem (mem_singleton_self _))))
  obtain ⟨corner,sum⟩ := Shared.affine_sum ha hb hx (p.read hx).1 hy (q.read hy).1 ne out ad ae
  obtain ⟨v,hv⟩ := F.ray_of_ne (hx.independent hy ne).sum_ne
  have line := hx.sum_line hy hv
  have new := s.raise_origin hv ha m (fresh _ line)
  have vw : w ≠ v := fun eq => out (eq.symm ▸ line)
  obtain ⟨c,hc⟩ := F.ray_of_ne (ha.independent hv vw).sum_ne
  exact hb.mark_unique vw (sum.read hv) (s.read hv).1 (corner.read hc) (new.read hc)

theorem zero_left (p : F.Lift G 0 x') : x' = 0 := p.unique (zero _ _)

theorem weak_sum (p : F.Lift G x x') (q : F.Lift G y y') (s : F.Lift G (x+y) z')
    (apart : ∀ d e, F.Ray d x → F.Ray e y → d ≠ e) : x'+y' = z' := by
  by_cases a : x = 0
  · subst x
    rw [zero_add] at s
    rw [p.zero_left,zero_add,q.unique s]
  by_cases b : y = 0
  · subst y
    rw [add_zero] at s
    rw [q.zero_left,add_zero,p.unique s]
  obtain ⟨d,hx⟩ := F.ray_of_ne a
  obtain ⟨e,hy⟩ := F.ray_of_ne b
  exact p.independent_sum q s hx hy (apart _ _ hx hy)

theorem sum_ray (p : F.Lift G x x') (q : F.Lift G y y') (hz : F.Ray u (x+y)) :
    u ∈ G.area := by
  by_cases a : x = 0
  · subst x
    rw [zero_add] at hz
    exact (q.read hz).1.mem
  by_cases b : y = 0
  · subst y
    rw [add_zero] at hz
    exact (p.read hz).1.mem
  obtain ⟨d,hx⟩ := F.ray_of_ne a
  obtain ⟨e,hy⟩ := F.ray_of_ne b
  exact G.closed (insert_subset (p.read hx).1.mem (singleton_subset_iff.mpr (q.read hy).1.mem))
    (hx.sum_line hy hz)

theorem sum_exists (p : F.Lift G x x') (q : F.Lift G y y') : ∃ w, F.Lift G (x+y) w := by
  by_cases e : x+y = 0
  · rw [e]
    exact ⟨_,zero _ _⟩
  obtain ⟨d,hd⟩ := F.ray_of_ne e
  exact make hd (p.sum_ray q hd)

end QIso.Projective.Patch.Lift
