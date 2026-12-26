import Supplement.MoveOne

/-!
# Matching one vector while fixing a small subspace

Two auxiliary vectors suffice, even over the binary field. Each of
the three rank-one moves preserves the quadratic marking itself.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (O : Model K V) (hi : 9 ≤ finrank K V)

/-- A single displacement has image in one line. -/
def Step (g : fullGroup O) := ∃ u : V, ∀ z, g.val z - z ∈ (K ∙ u : Submodule K V)

def steps := Subgroup.closure {g : fullGroup O | Step O g}

omit [Finite K] in
theorem match_spare {W : Submodule K V} (hd : ∀ U : Submodule K V,
    W ≤ U → finrank K U ≤ finrank K W + 2 → ∃ P : Pair O, P.u ∈ perp O.B U ∧ P.v ∈ perp O.B U) {x y : V}
    (nx : x ∉ W) (ny : y ∉ W)
    (b : O.B y y = O.B x x) (q : O.q y = O.q x) (k : ∀ w ∈ W, O.B y w = O.B x w) :
    ∃ g : fullGroup O, g ∈ steps O ∧ (∀ w ∈ W, g.val w = w) ∧ g.val x = y := by
  let L := W ⊔ K ∙ y
  have lw : W ≤ L := le_sup_left
  have ly : y ∈ L := Submodule.mem_sup_right (mem_span_singleton_self y)
  have ld : finrank K L ≤ finrank K W + 1 := grow W y
  obtain ⟨f,fw,fx⟩ := LinearMap.exists_extend_of_notMem ((O.B.right x).comp W.subtype)
    nx (O.B x x + 1)
  obtain ⟨r,away,rb,rq,fr⟩ := realize_with O (L ⊔ K ∙ x) (hd _ (lw.trans le_sup_left) (by have := grow L x; omega)) x f
  have rx : O.B r x ≠ O.B x x := by
    rw [fr x (Submodule.mem_sup_right (mem_span_singleton_self _)),fx]
    simp
  have rw' (w : V) (mw : w ∈ W) : O.B r w = O.B x w :=
    (fr w (Submodule.mem_sup_left (lw mw))).trans (DFunLike.congr_fun fw ⟨w,mw⟩)
  obtain ⟨l,hw,hy⟩ := LinearMap.exists_extend_of_notMem ((O.B.right y).comp W.subtype)
    ny (O.B y y + 1)
  have nr : r ∉ L := fun h => away (Submodule.mem_sup_left h)
  obtain ⟨u,hl,hr⟩ := LinearMap.exists_extend_of_notMem (l.comp L.subtype)
    nr (O.B r r + 1)
  obtain ⟨s,_,sb,sq,fs⟩ := realize_with O (L ⊔ K ∙ r) (hd _ (lw.trans le_sup_left) (by have := grow L r; omega)) y u
  have sl (z : V) (m : z ∈ L) : O.B s z = l z :=
    (fs z (Submodule.mem_sup_left m)).trans (DFunLike.congr_fun hl ⟨z,m⟩)
  have sr : O.B s r ≠ O.B r r := by
    rw [fs r (Submodule.mem_sup_right (mem_span_singleton_self _)),hr]
    simp
  have sy : O.B s y ≠ O.B y y := by rw [sl y ly,hy]; simp
  have sw (w : V) (mw : w ∈ W) : O.B s w = O.B y w :=
    (sl _ (lw mw)).trans (DFunLike.congr_fun hw ⟨_,mw⟩)
  obtain ⟨a,ha,ax,aw,sa⟩ := move O rb rq rx
  obtain ⟨c,hc,cr,cw,sc⟩ := move O ((sb.trans b).trans rb.symm) ((sq.trans q).trans rq.symm) sr
  obtain ⟨d,hd,dy,dw,sd⟩ := move O sb sq sy
  refine ⟨(⟨d,hd⟩ : fullGroup O)⁻¹ * ⟨c,hc⟩ * ⟨a,ha⟩,?_,?_,?_⟩
  · have m (g : fullGroup O) (h : Step O g) : g ∈ steps O := Subgroup.subset_closure h
    exact (steps O).mul_mem ((steps O).mul_mem ((steps O).inv_mem (m _ ⟨_,sd⟩))
      (m _ ⟨_,sc⟩)) (m _ ⟨_,sa⟩)
  · intro w m
    change d.symm (c (a w)) = w
    rw [aw _ (rw' w m),cw _ (((sw w m).trans (k w m)).trans (rw' w m).symm),
      d.symm_apply_eq,dw _ (sw w m)]
  change d.symm (c (a x)) = y
  rw [ax,cr,d.symm_apply_eq,dy]

theorem match_steps {W : Submodule K V} (hd : 2 * finrank K W + 7 ≤ finrank K V) {x y : V}
    (nx : x ∉ W) (ny : y ∉ W)
    (b : O.B y y = O.B x x) (q : O.q y = O.q x) (k : ∀ w ∈ W, O.B y w = O.B x w) :
    ∃ g : fullGroup O, g ∈ steps O ∧ (∀ w ∈ W, g.val w = w) ∧ g.val x = y := by
  exact match_spare O (fun U _ d => spare O U (by omega)) nx ny b q k

include hi in
theorem match_fixed {w x y : V}
    (nx : x ∉ (K ∙ w : Submodule K V)) (ny : y ∉ (K ∙ w : Submodule K V))
    (b : O.B y y = O.B x x) (q : O.q y = O.q x) (k : O.B y w = O.B x w) :
    ∃ g : fullGroup O, g.val w = w ∧ g.val x = y := by
  have t (u : V) (m : u ∈ (K ∙ w : Submodule K V)) : O.B y u = O.B x u := by
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp m
    rw [O.B.scale,O.B.scale,k]
  obtain ⟨g,_,h,e⟩ := match_steps O (W := K ∙ w)
    (by have := size_line K w; omega) nx ny b q t
  exact ⟨g,h w (mem_span_singleton_self w),e⟩

end QIso.Supplement.Isometry
