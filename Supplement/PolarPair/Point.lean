import Supplement.PolarPair.Growth

/-!
# Moving singular vectors with a prescribed nonzero pairing

First match the image modulo the center direction. The one-vector
criterion proves that the correction is an admissible long root.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

structure FullAt (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x : V) : Prop where
  nz : x ≠ 0
  sing : Singular O x
  long : ∀ t, Admits O t → HasLong H O x t
  all : ∀ w, O.B x w = 0 → w ∈ growth H sing

theorem FullAt.conj (a : FullAt H O x) (m : g ∈ H) (u : g ∈ fullGroup O) :
    FullAt H O (g x) := by
  refine ⟨fun e => a.nz (g.injective (e.trans (map_zero g).symm)),a.sing.image u,
    fun t h => (a.long t h).conj m u,?_⟩
  intro w
  obtain ⟨v,rfl⟩ := g.surjective w
  intro n
  refine ⟨n,fun c => ?_⟩
  rw [←map_smul]
  rw [u.1] at n
  exact ((a.all v n).2 c).conj m u

theorem FullAt.short [Finite V] (a : FullAt H O x) (sub : H ≤ fullGroup O)
    (s : Singular O w) (m : O.B x w = 0) : HasShort H O x w := by
  obtain ⟨r,p⟩ := Recognition.root a.sing s m
  have h : Short O x w r.val := p
  exact ⟨_,prescribe (available (a.all w m)) a.sing a.nz m sub a.long h.slide r.property,h⟩

theorem FullAt.correct (a : FullAt H O x) (b : Singular O y) (n : O.B x y ≠ 0)
    (c : K) (e : Singular O (y+c • x)) : ∃ g ∈ H, g y = y+c • x := by
  have t : shift O x (c / O.B x y) y = y+c • x := by rw [shift,div_mul_cancel₀ _ n]
  have u : Admits O (c / O.B x y) :=
    at_one_vector a.sing n (by rw [t,e.1,b.1]) (by rw [t,e.2,b.2])
  obtain ⟨g,m,h⟩ := a.long _ u
  exact ⟨g,m,(h y).trans t⟩

theorem FullAt.move (a : FullAt H O x) (sub : H ≤ fullGroup O) (b : Singular O y)
    (e : Singular O z) (n : O.B x y ≠ 0) (same : O.B x z = O.B x y) :
    ∃ g ∈ H, g y = z := by
  let w := (O.B x y)⁻¹ • (z-y)
  have p : O.B x w = 0 := by rw [show w = _ from rfl,O.B.scale,O.B.sub_right,same,sub_self,mul_zero]
  obtain ⟨f,r,d,k⟩ := available (a.all w p)
  let c := twist O * O.B w y + d * O.B x y
  have u : f y = z+c • x := by
    rw [k,step,←add_assoc,show O.B x y • w = z-y from smul_inv_smul₀ n _,
      add_sub_cancel,add_assoc,←add_smul]
  have l := b.image (sub r)
  rw [u] at l
  obtain ⟨g,m,h⟩ := a.correct e (same ▸ n) c l
  refine ⟨g⁻¹*f,H.mul_mem (H.inv_mem m) r,?_⟩
  change g.symm (f y) = _
  rw [u,←h,g.symm_apply_apply]

end QIso.Supplement.PolarPair
