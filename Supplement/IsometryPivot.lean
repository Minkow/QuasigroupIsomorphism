import Supplement.IsometryPatch

/-!
# The alternating displacement case

If no vector affords a rank-one reduction, the displacement pairing
vanishes on the diagonal. Two cross pairings then give a pivot.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Sesqui Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {g : V ≃ₗ[K] V} {x y : V}

def plane (K : Type v) [Field K] [Module K V] (u v : V) : Submodule K V := (K ∙ u) ⊔ (K ∙ v)

def Small (g : V ≃ₗ[K] V) : Prop :=
  ∃ u v : V, ∀ z, delta g z ∈ plane K u v

theorem in_plane (a b : K) (u v : V) : a • u + b • v ∈ plane K u v :=
  Submodule.mem_sup.mpr ⟨_,mem_span_singleton.mpr ⟨a,rfl⟩,_,
    mem_span_singleton.mpr ⟨b,rfl⟩,rfl⟩

def pivot (B : Form K V) (g : V ≃ₗ[K] V) (x y : V) : End K V where
  toFun z := (B (delta g y) z / B (delta g y) x) • x +
    (B (delta g x) z / B (delta g x) y) • y
  map_add' a b := by
    rw [B.add,B.add,add_div,add_div,add_smul,add_smul]
    abel
  map_smul' c z := by
    rw [B.scale,B.scale,mul_div_assoc,mul_div_assoc,mul_smul,mul_smul,smul_add]
    rfl

theorem pivot_apply (B : Form K V) (z : V) :
    pivot B g x y z = (B (delta g y) z / B (delta g y) x) • x +
      (B (delta g x) z / B (delta g x) y) • y := rfl

theorem pivot_cross (B : Form K V) (alt : ∀ z, B (delta g z) z = 0)
    (a : B (delta g x) y ≠ 0) (b : B (delta g y) x ≠ 0) (z t : V) :
    B (delta g (pivot B g x y z)) (t - pivot B g x y t) = 0 := by
  have u : B (delta g x) (t - pivot B g x y t) = 0 := by
    rw [B.sub_right,pivot_apply,B.add,B.scale,alt,mul_zero,zero_add,B.scale,
      div_mul_cancel₀ _ a,sub_self]
  have v : B (delta g y) (t - pivot B g x y t) = 0 := by
    rw [B.sub_right,pivot_apply,B.add,B.scale,B.scale,alt,mul_zero,add_zero,
      div_mul_cancel₀ _ b,sub_self]
  rw [pivot_apply B z,map_add,map_smul,map_smul,B.add_left,B.scale_left,u,B.scale_left,v,
    mul_zero,mul_zero,add_zero]

theorem reduce_two [Finite V] (h : g ∈ fullGroup O) (ne : g ≠ 1)
    (alt : ∀ x, O.B (delta g x) x = 0) :
    ∃ r ∈ fullGroup O, Small r ∧ (∀ z, g z = z → r z = z) ∧
      ∃ x, g x ≠ x ∧ r x = g x := by
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ x := by
    by_contra! e
    exact ne (LinearEquiv.ext e)
  obtain ⟨y,a⟩ : ∃ y, O.B (delta g x) y ≠ 0 :=
    not_forall.mp fun t => hx (sub_eq_zero.mp (O.B.reg _ t))
  have b : O.B (delta g y) x ≠ 0 := by
    intro t
    have d := alt (x+y)
    rw [map_add,O.B.add_left,O.B.add,O.B.add,alt,alt,t,zero_add,zero_add,add_zero] at d
    exact a d
  obtain ⟨r,hr,eq⟩ := patch_isometry h (pivot_cross O.B alt a b)
  refine ⟨r,hr,⟨delta g x,delta g y,fun z => ?_⟩,?_,x,hx,?_⟩
  · rw [delta_apply (g := r) z,eq,patch_delta,pivot_apply,map_add,map_smul,map_smul]
    exact in_plane _ _ _ _
  · intro z t
    rw [eq,patch_apply,pivot_apply,fixed h y z t,fixed h x z t,zero_div,zero_div,
      zero_smul,zero_smul,zero_add,map_zero,sub_zero,zero_add]
  rw [eq,patch_apply,pivot_apply,div_self b,alt,zero_div,one_smul,zero_smul,add_zero,
    sub_self,add_zero]

theorem reduce [Finite V] (h : g ∈ fullGroup O) (ne : g ≠ 1) :
    ∃ r ∈ fullGroup O, Small r ∧ (∀ z, g z = z → r z = z) ∧
      ∃ x, g x ≠ x ∧ r x = g x := by
  by_cases alt : ∀ x, O.B (delta g x) x = 0
  · exact reduce_two h ne alt
  push_neg at alt
  obtain ⟨x,e⟩ := alt
  rw [delta_apply,O.B.sub_left,sub_ne_zero] at e
  obtain ⟨r,hr,hit,fix,s⟩ := move O (h.1 x x) (h.2 x) e
  refine ⟨r,hr,⟨x-g x,0,fun z => Submodule.mem_sup_left (s z)⟩,
    fun z t => fix z ?_,x,fun eq => e (by rw [eq]),hit⟩
  have u := fixed h x z t
  rwa [delta_apply,O.B.sub_left,sub_eq_zero] at u

end QIso.Supplement.Isometry
