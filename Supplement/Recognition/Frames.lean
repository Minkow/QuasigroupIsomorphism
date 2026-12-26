import Supplement.Recognition.Mimic

/-!
# Singular frames of length at most three

For pairs the ordered pairing is prescribed. The third vector used in
the counting argument is perpendicular to both of the first two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z a b c : V}

theorem span_out (K : Type v) [Field K] [Module K V] {x y a : V}
    (g : V ≃ₗ[K] V) (h : g x = a) (n : y ∉ (K ∙ x : Submodule K V)) :
    g y ∉ (K ∙ a : Submodule K V) := by
  rintro m
  obtain ⟨k,t⟩ := mem_span_singleton.mp m
  rw [←h,←map_smul] at t
  exact n (mem_span_singleton.mpr ⟨k,g.injective t⟩)

theorem coords {z : V} (h : z ∈ plane K x y) : ∃ i j : K, i • x + j • y = z := by
  obtain ⟨s,l,t,r,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨i,rfl⟩ := mem_span_singleton.mp l
  obtain ⟨j,rfl⟩ := mem_span_singleton.mp r
  exact ⟨i,j,e⟩

theorem perp_plane (h : O.B z x = 0) (k : O.B z y = 0) : z ∈ perp O.B (plane K x y) := by
  intro t m
  obtain ⟨i,j,rfl⟩ := coords m
  rw [O.B.add,O.B.scale,O.B.scale,h,k,mul_zero,mul_zero,zero_add]

structure Extends (O : Model K V) (U : Submodule K V) (z : V) : Prop where
  out : z ∉ U
  good : Singular O z
  orth : z ∈ perp O.B U

theorem Extends.nz {U : Submodule K V} (e : Extends O U z) : z ≠ 0 :=
  fun k => e.out (k.symm ▸ U.zero_mem)

theorem Extends.image (h : Extends O (plane K x y) z) (g : fullGroup O)
    (ax : g.val x = a) (by' : g.val y = b) : Extends O (plane K a b) (g.val z) := by
  refine ⟨?_,h.good.image g.property,?_⟩
  · intro m
    obtain ⟨i,j,t⟩ := coords m
    rw [←ax,←by',←map_smul,←map_smul,←map_add] at t
    exact h.out ((g.val.injective t) ▸ in_plane i j x y)
  rw [←ax,←by']
  apply perp_plane
  · rw [g.property.1]
    exact h.orth x (Submodule.mem_sup_left (mem_span_singleton_self _))
  rw [g.property.1]
  exact h.orth y (Submodule.mem_sup_right (mem_span_singleton_self _))

variable [Finite K] [Finite V] (hi : 17 ≤ finrank K V)
include hi

theorem sing_one (n : x ≠ 0) (m : a ≠ 0) (s : Singular O x) (t : Singular O a) :
    ∃ g : fullGroup O, g.val x = a := by
  obtain ⟨g,_,e⟩ := match_fixed O hi (w := 0) (x := x) (y := a)
    (by rwa [span_zero_singleton,mem_bot]) (by rwa [span_zero_singleton,mem_bot])
    (t.1.trans s.1.symm) (t.2.trans s.2.symm) (by simp)
  exact ⟨g,e⟩

theorem sing_two (n : x ≠ 0) (m : a ≠ 0) (s : Singular O x) (t : Singular O a)
    (ny : y ∉ (K ∙ x : Submodule K V)) (nb : b ∉ (K ∙ a : Submodule K V))
    (u : Singular O y) (v : Singular O b) (e : O.B b a = O.B y x) :
    ∃ g : fullGroup O, g.val x = a ∧ g.val y = b := by
  obtain ⟨g,gx⟩ := sing_one hi n m s t
  have h := u.image g.property
  have k : O.B b a = O.B (g.val y) a := by
    rw [e,←gx,g.property.1]
  obtain ⟨l,la,ly⟩ := match_fixed O hi (span_out K g.val gx ny) nb
    (v.1.trans h.1.symm) (v.2.trans h.2.symm) k
  exact ⟨l*g,(congrArg l.val gx).trans la,ly⟩

theorem sing_three (n : x ≠ 0) (m : a ≠ 0) (s : Singular O x) (t : Singular O a)
    (u : Extends O (K ∙ x) y) (v : Extends O (K ∙ a) b)
    (r : Extends O (plane K x y) z) (w : Extends O (plane K a b) c) :
    ∃ g : Derived O, g.val x = a ∧ g.val y = b ∧ g.val z = c := by
  obtain ⟨g,gx,gy⟩ := sing_two hi n m s t u.out v.out u.good v.good
    ((v.orth _ (mem_span_singleton_self _)).trans (u.orth _ (mem_span_singleton_self _)).symm)
  have h := r.image g gx gy
  obtain ⟨l,k,lz⟩ := match_subspace O hi ((plane_size K a b).trans (by decide))
    h.out w.out (w.good.1.trans h.good.1.symm) (w.good.2.trans h.good.2.symm)
    (fun i j => (w.orth i j).trans (h.orth i j).symm)
  obtain ⟨d,dx,dy,dz⟩ := mimic O hi (l*g) x y z
  exact ⟨d,dx.trans ((congrArg l.val gx).trans
    (k a (Submodule.mem_sup_left (mem_span_singleton_self _)))),
    dy.trans ((congrArg l.val gy).trans
      (k b (Submodule.mem_sup_right (mem_span_singleton_self _)))),dz.trans lz⟩

end QIso.Supplement.Recognition
