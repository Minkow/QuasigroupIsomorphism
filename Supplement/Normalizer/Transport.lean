import Supplement.IsometryPerfect

/-!
# Matching one vector while fixing another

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
  [Finite K] [Finite V] (O : Model K V) (hi : 35 < finrank K V)

include hi in
theorem match_fixed {w x y : V}
    (nx : x ∉ (K ∙ w : Submodule K V)) (ny : y ∉ (K ∙ w : Submodule K V))
    (b : O.B y y = O.B x x) (q : O.q y = O.q x) (k : O.B y w = O.B x w) :
    ∃ g : fullGroup O, g.val w = w ∧ g.val x = y := by
  let W : Submodule K V := K ∙ w
  let L := plane K w y
  have mw : w ∈ W := mem_span_singleton_self w
  have lw : w ∈ L := Submodule.mem_sup_left mw
  have ly : y ∈ L := Submodule.mem_sup_right (mem_span_singleton_self y)
  have ld : finrank K L ≤ 2 := plane_size K w y
  obtain ⟨f,fw,fx⟩ := LinearMap.exists_extend_of_notMem ((O.B.right x).comp W.subtype)
    nx (O.B x x + 1)
  obtain ⟨r,away,rb,rq,fr⟩ := realize O hi (L ⊔ K ∙ x) (by have := grow L x; omega) x f
  have rx : O.B r x ≠ O.B x x := by
    rw [fr x (Submodule.mem_sup_right (mem_span_singleton_self _)),fx]
    simp
  have rw' : O.B r w = O.B x w :=
    (fr w (Submodule.mem_sup_left lw)).trans (DFunLike.congr_fun fw ⟨w,mw⟩)
  obtain ⟨l,hw,hy⟩ := LinearMap.exists_extend_of_notMem ((O.B.right y).comp W.subtype)
    ny (O.B y y + 1)
  have nr : r ∉ L := fun h => away (Submodule.mem_sup_left h)
  obtain ⟨u,hl,hr⟩ := LinearMap.exists_extend_of_notMem (l.comp L.subtype)
    nr (O.B r r + 1)
  obtain ⟨s,_,sb,sq,fs⟩ := realize O hi (L ⊔ K ∙ r) (by have := grow L r; omega) y u
  have sl (z : V) (m : z ∈ L) : O.B s z = l z :=
    (fs z (Submodule.mem_sup_left m)).trans (DFunLike.congr_fun hl ⟨z,m⟩)
  have sr : O.B s r ≠ O.B r r := by
    rw [fs r (Submodule.mem_sup_right (mem_span_singleton_self _)),hr]
    simp
  have sy : O.B s y ≠ O.B y y := by rw [sl y ly,hy]; simp
  have sw : O.B s w = O.B y w := (sl _ lw).trans (DFunLike.congr_fun hw ⟨_,mw⟩)
  obtain ⟨a,ha,ax,aw,_⟩ := move O rb rq rx
  obtain ⟨c,hc,cr,cw,_⟩ := move O ((sb.trans b).trans rb.symm) ((sq.trans q).trans rq.symm) sr
  obtain ⟨d,hd,dy,dw,_⟩ := move O sb sq sy
  refine ⟨(⟨d,hd⟩ : fullGroup O)⁻¹ * ⟨c,hc⟩ * ⟨a,ha⟩,?_,?_⟩
  · change d.symm (c (a w)) = w
    rw [aw _ rw',cw _ ((sw.trans k).trans rw'.symm),d.symm_apply_eq,dw _ sw]
  change d.symm (c (a x)) = y
  rw [ax,cr,d.symm_apply_eq,dy]

end QIso.Supplement.Isometry
