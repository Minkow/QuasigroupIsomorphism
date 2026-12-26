import Supplement.PolarPair.Roots

/-!
# The subspace of available parameters

The central coefficient may depend on the scalar. Existence for
every scalar makes the parameters a vector subspace. A full set of
long roots then removes this freedom.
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

def growth (H : Subgroup (V ≃ₗ[K] V)) (s : Singular O x) : Submodule K V where
  carrier := {w | O.B x w = 0 ∧ ∀ a : K, HasSlide H O x (a • w)}
  zero_mem' := ⟨O.B.zero_right _,fun a => by
    rw [smul_zero]
    exact ⟨1,H.one_mem,0,(zero_long O x).slide⟩⟩
  add_mem' {u v} hu hv := ⟨by rw [O.B.add,hu.1,hv.1,zero_add], fun a => by
    rw [smul_add]
    exact (hu.2 a).add (hv.2 a) s (by rw [O.B.scale,hu.1,mul_zero])
      (by rw [O.B.scale,hv.1,mul_zero])⟩
  smul_mem' c v m := ⟨by rw [O.B.scale,m.1,mul_zero],fun a => by rw [smul_smul]; exact m.2 _⟩

variable {s : Singular O x}

theorem Roots.grows (a : Roots H O x w) (s : Singular O x) (o : O.B x w = 0) :
    w ∈ growth H s := ⟨o,fun t => (a t).slide⟩

theorem own (H : Subgroup (V ≃ₗ[K] V)) (s : Singular O x) : x ∈ growth H s := by
  refine ⟨s.1,fun c => ⟨1,H.one_mem,-(c + twist O * O.s.σ c),fun v => ?_⟩⟩
  change v = v + _ + _
  rw [step,O.B.scale_left,O.twist,smul_smul,←add_smul,neg_mul,neg_smul,
    show O.B x v * c + O.s.σ O.s.η * (O.s.σ c * O.B x v) =
      (c + twist O * O.s.σ c) * O.B x v by unfold twist; ring,
    add_assoc,add_neg_cancel,add_zero]

theorem grow_move (a : w ∈ growth H s) (m : g ∈ H) (e : g ∈ fullGroup O) (b : g x = x) :
    g w ∈ growth H s := by
  refine ⟨by rw [←b,e.1]; exact a.1,fun c => ?_⟩
  have v := (a.2 c).conj m e
  rwa [map_smul,b] at v

theorem available (a : w ∈ growth H s) : HasSlide H O x w := by
  simpa only [one_smul] using a.2 1

theorem prescribe (a : HasSlide H O x w) (s : Singular O x) (n : x ≠ 0)
    (m : O.B x w = 0) (sub : H ≤ fullGroup O) (l : ∀ t, Admits O t → HasLong H O x t)
    (b : Slide O x w t g) (e : g ∈ fullGroup O) : g ∈ H := by
  obtain ⟨f,r,d,p⟩ := a
  have z := b.difference p s m
  have c := z.admits s n ((fullGroup O).mul_mem e ((fullGroup O).inv_mem (sub r)))
  have u := H.mul_mem ((l _ c).mem z) r
  rwa [inv_mul_cancel_right] at u

end QIso.Supplement.PolarPair
