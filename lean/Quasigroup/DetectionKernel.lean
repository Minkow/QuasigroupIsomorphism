import Quasigroup.DetectionScalar

/-! Separation in the projected module needs no extension of a functional
from a subspace. The detector is defined on the entire section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {R : Section G X M} {F : A →+ B →+ End X}

open Congruence
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
  {V : Type j} [AddCommGroup V] [Module (ZMod p) V]
  (q : V →+ A) (r : V →+ B)

variable {H : Subgroup G} (ρ : H →* (Module.End (ZMod p) V)ˣ)

def Invariant (F : A →+ B →+ End X) :=
  ∀ (g : H) x y z, F (q ((ρ g).val x)) (r ((ρ g).val y)) (g.val • z) = F (q x) (r y) z

variable (ok : ∀ a b, Pass R (F a b)) (inv : Invariant q r ρ F)
include inv

theorem equivariant (f : M →ₗ[ZMod p] ZMod p) :
    letI := bilAct ρ
    Elimination.Equivariant (p := p) (M := M) (W := Bil p V) H (probe q r (descend ok) f) := by
  letI := bilAct ρ
  intro g m
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change probe q r (descend ok) f (g.val • m) x y =
    probe q r (descend ok) f m ((ρ g⁻¹).val x) ((ρ g⁻¹).val y)
  have e := inv g ((ρ g⁻¹).val x) ((ρ g⁻¹).val y)
  rw [map_inv,Frame.back,Frame.back] at e
  rw [probe_apply,probe_apply,param_action ok g.val e,map_inv]

variable (onto₁ : Function.Surjective q) (onto₂ : Function.Surjective r)
include onto₁ onto₂

theorem kills {m : M} (h : m ∈ blind ρ M) (a : A) (b : B) :
    descend ok a b m = 0 := by
  by_contra ne
  obtain ⟨f,hf⟩ := SmallIndex.prescribed (K := ZMod p) _ ne 1
  have k := h _ (equivariant q r ρ ok inv f)
  obtain ⟨x,rfl⟩ := onto₁ a
  obtain ⟨y,rfl⟩ := onto₂ b
  have t : f (descend ok (q x) (r y) m) = 0 :=
    LinearMap.congr_fun (LinearMap.congr_fun k x) y
  exact one_ne_zero (hf.symm.trans t)

include ok in
theorem detects {m : M} (h : m ∈ blind ρ M) {z : X} (rep : R.rel z m) (a : A) (b : B) :
    F a b z ∈ R.kernel := by
  have w := descends ok a b rep
  rw [kills q r ρ ok inv onto₁ onto₂ h] at w
  exact w

end QIso.Detection
