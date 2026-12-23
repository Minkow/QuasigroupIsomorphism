import Supplement.MoveOne

/-!
# Moving two vectors off a prescribed subspace

A first rank-one isometry reaches a vector outside all constraints.
A second isometry reaches the perpendicular space. When moving the
second vector of a pair both steps fix the first vector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (O : Model K V) {U : Submodule K V}

theorem boundary_value {w : V} (h : w = 0 ∨ w ∉ U) (z : V) :
    ∃ f : Dual K V, (∀ t ∈ U, f t = 0) ∧ f w = O.B z w := by
  rcases h with rfl|e
  · exact ⟨0,fun _ _ => rfl,by simp⟩
  obtain ⟨f,a,b⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) e (O.B z w)
  exact ⟨f,fun t m => DFunLike.congr_fun a ⟨t,m⟩,b⟩

variable [Finite V] [Finite K] (hi : 35 < finrank K V) (cap : finrank K U ≤ 12)
include hi cap

theorem relocate {w x : V} (hw : w = 0 ∨ w ∉ U) (ne : x ∉ (K ∙ w : Submodule K V)) :
    ∃ g ∈ fullGroup O, g w = w ∧ g x ∈ perp O.B U ∧ g x ∉ U := by
  let W : Submodule K V := K ∙ w
  let T : Submodule K V := U ⊔ W
  have t : finrank K T ≤ finrank K U + 1 := grow U w
  have lw : w ∈ W := mem_span_singleton_self _
  have tw : w ∈ T := Submodule.mem_sup_right lw
  have ne' (c : K) : c + 1 ≠ c := by simp
  obtain ⟨f,fw,fx⟩ := LinearMap.exists_extend_of_notMem ((O.B.right x).comp W.subtype)
    ne (O.B x x + 1)
  obtain ⟨r,out,b,q,e⟩ := realize O hi (T ⊔ K ∙ x)
    (by have := grow T x; omega) x f
  have rx : O.B r x ≠ O.B x x := by
    rw [e x (Submodule.mem_sup_right (mem_span_singleton_self _)),fx]
    exact ne' _
  obtain ⟨g,hg,gx,fixg,_⟩ := move O b q rx
  have gw : g w = w := fixg w
    ((e w (Submodule.mem_sup_left tw)).trans (DFunLike.congr_fun fw ⟨w,lw⟩))
  obtain ⟨l,lu,lw'⟩ := boundary_value O hw r
  have nr : r ∉ T := fun m => out (Submodule.mem_sup_left m)
  obtain ⟨p,pt,pr⟩ := LinearMap.exists_extend_of_notMem (l.comp T.subtype)
    nr (O.B r r + 1)
  obtain ⟨s,away,bb,qq,ee⟩ := realize O hi (T ⊔ K ∙ r)
    (by have := grow T r; omega) r p
  have sr : O.B s r ≠ O.B r r := by
    rw [ee r (Submodule.mem_sup_right (mem_span_singleton_self _)),pr]
    exact ne' _
  obtain ⟨k,hk,kr,fixk,_⟩ := move O bb qq sr
  have same (y : V) (m : y ∈ T) : O.B s y = l y :=
    (ee y (Submodule.mem_sup_left m)).trans (DFunLike.congr_fun pt ⟨_,m⟩)
  refine ⟨k*g,(fullGroup O).mul_mem hk hg,?_,?_,?_⟩
  · change k (g w) = w
    rw [gw,fixk w ((same w tw).trans lw')]
  · change k (g x) ∈ _
    rw [gx,kr]
    exact fun y m => (same y (Submodule.mem_sup_left m)).trans (lu y m)
  change k (g x) ∉ _
  rw [gx,kr]
  exact fun m => away (Submodule.mem_sup_left (Submodule.mem_sup_left m))

theorem relocate_two (x y : V) :
    ∃ g ∈ fullGroup O, g x ∈ perp O.B U ∧ g y ∈ perp O.B U := by
  have first (v : V) : ∃ g ∈ fullGroup O, g v ∈ perp O.B U ∧ (g v = 0 ∨ g v ∉ U) := by
    by_cases z : v = 0
    · subst v
      exact ⟨1,(fullGroup O).one_mem,(perp O.B U).zero_mem,Or.inl rfl⟩
    have ne : v ∉ (K ∙ (0 : V) : Submodule K V) := by rwa [span_zero_singleton,mem_bot]
    obtain ⟨g,m,_,t,a⟩ := relocate O hi cap (Or.inl rfl) ne
    exact ⟨g,m,t,Or.inr a⟩
  obtain ⟨g,m,t,a⟩ := first x
  by_cases e : g y ∈ (K ∙ g x : Submodule K V)
  · obtain ⟨c,h⟩ := mem_span_singleton.mp e
    exact ⟨g,m,t,h ▸ (perp O.B U).smul_mem c t⟩
  obtain ⟨k,hk,fix,h,_⟩ := relocate O hi cap a e
  exact ⟨k*g,(fullGroup O).mul_mem hk m,show k (g x) ∈ _ from fix.symm ▸ t,h⟩

end QIso.Supplement.Isometry
