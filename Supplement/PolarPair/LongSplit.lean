import Supplement.PolarPair.Available

/-!
# Separating one long root from the mixed term

Moving the direction x to x+y adds a short root and a long root at y.
This identity holds without dividing by two.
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

variable {r f : V ≃ₗ[K] V}

theorem Long.split (a : Long O x d g) (b : Long O y d h)
    (s : Singular O x) (u : Singular O y) (v : O.B x y = 0)
    (m : Admits O d) (p : Short O x (d • y) r) :
    Long O (x+y) d (r*h*g) := by
  have l : r x = x :=
    p.slide.fixes s.1 (by rw [O.B.scale_left,O.B.flip_zero v,mul_zero])
  have k : r y = y :=
    p.slide.fixes v (by rw [O.B.scale_left,u.1,mul_zero])
  have t : h x = x := by rw [b,O.B.flip_zero v,mul_zero,zero_smul,add_zero]
  intro z
  change r (h (g z)) = _
  rw [a,map_add,map_smul,t,b,map_add,map_smul,map_add,map_smul,l,k,p,step,
    O.B.scale_left,O.twist,←mul_assoc (O.s.σ O.s.η),m.fixed,smul_smul,O.B.add_left,
    mul_add,add_smul,smul_add,smul_add,mul_comm (O.B x z) d]
  abel

theorem extract_long [Finite V] (a : Long O x d g)
    (s : Singular O x) (u : Singular O y) (v : O.B x y = 0) (m : Admits O d)
    (i : f ∈ fullGroup O) (p : f x = x+y)
    (b : HasShort H O x (d • y)) (e : ⁅f,g⁆ ∈ H) : HasLong H O y d := by
  obtain ⟨r,l,k⟩ := b
  obtain ⟨h,_,w⟩ := m.realize u
  have z := a.conj i
  rw [p] at z
  have q : f*g*f⁻¹ = r*h*g := LinearEquiv.ext (fun t =>
    (z t).trans ((a.split w s u v m k) t).symm)
  rw [commutatorElement_def,q,mul_inv_cancel_right] at e
  exact ⟨h,(H.mul_mem_cancel_left l).mp e,w⟩

theorem short_derived [Finite V] [Finite K] (hi : 17 ≤ finrank K V)
    (s : Singular O x) (u : Singular O y) (v : O.B x y = 0) :
    HasShort (Recognition.Derived O) O x y := by
  obtain ⟨g,a⟩ := derived_root (by omega) s u v
  exact ⟨g,g.property,a⟩

theorem long_derived [Finite V] [Finite K] (hi : 17 ≤ finrank K V)
    (s : Singular O x) (u : Singular O y) (v : O.B x y = 0) (m : Admits O d)
    (i : f ∈ fullGroup O) (p : f x = x+y) : HasLong (Recognition.Derived O) O y d := by
  obtain ⟨g,r,a⟩ := m.realize s
  exact extract_long a s u v m i p
    (short_derived hi s (u.scale d) (by rw [O.B.scale,v,mul_zero]))
    (Subgroup.commutator_mem_commutator i r)

end QIso.Supplement.PolarPair
