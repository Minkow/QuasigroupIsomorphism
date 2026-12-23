import Quasigroup.OuterAction

/-!
# Every multiplicity above the socle

Modulo the socle, the pointwise stabilizer of the simple quotients
embeds into their outer automorphism groups. The remaining cost is
exactly the cost of the permutation image on the quotient kernels.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Coordinate Equiv
universe u
variable {G : Type u} [Group G]

theorem inner_action (i : Coordinate (socle G)) (s : socle G) :
    MulAut.conj (i.proj s) = actFactor i (inclusion socle_le s) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨y,rfl⟩ := i.onto t
  rw [act_proj,MulAut.conj_apply]
  change _ = i.proj (MulAut.conjNormal s.val y)
  rw [MulAut.conjNormal_val,MulAut.conj_apply,map_mul,map_mul,map_inv]

def toKernel (G : Type u) [Group G] : socle G →* (toOuter G).ker :=
  (inclusion socle_le).codRestrict _ fun s =>
    (outer_kernel _).mpr fun i => ⟨_,inner_action i s⟩

variable [Finite G]

theorem Reduced.kernel (h : Reduced G) : Function.Bijective (toKernel G) := by
  refine ⟨fun x y e => Subtype.ext (congrArg (fun a : (toOuter G).ker => a.val.val) e),?_⟩
  intro x
  choose t ht using (outer_kernel x.val).mp x.property
  obtain ⟨s,hs⟩ := Coordinate.surjective t
  refine ⟨s,Subtype.ext (Subtype.ext (h.faithful ?_))⟩
  apply MulEquiv.ext
  intro u
  apply h.separate
  funext i
  change i.proj (onSocle G (inclusion socle_le s).val u) =
    i.proj (onSocle G x.val.val u)
  have e : i.proj s = t i := congrFun hs i
  rw [← act_proj,← act_proj,← inner_action,e,ht]

theorem image_cost {H : Type u} [Group H] [Finite H] (f : G →* H) :
    omegaSum G = omegaSum f.ker + omegaSum f.range := by
  have eq := omega_extension f.rangeRestrict f.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict] at eq

theorem Reduced.above (h : Reduced G) (schreier : Schreier.{u}) :
    omegaSum G = omegaSum (socle G) + omegaSum (permAction G).range := by
  haveI (i : Coordinate (socle G)) : IsSolvable (Out i.Factor) :=
    schreier i.Factor i.nonab
  haveI : IsSolvable (∀ i : Coordinate (socle G), Out i.Factor) := soluble_pi
  have eq : omegaSum (toOuter G).ker = omegaSum (socle G) :=
    omegaWeight.congr (MulEquiv.ofBijective (toKernel G) h.kernel).symm
  rw [image_cost (permAction G)]
  change omegaSum (stabilizer G) + _ = _
  rw [image_cost (toOuter G),eq,omega_soluble (toOuter G).range,add_zero]

def PermutationBound (k : ℝ) := ∀ (I : Type u) [Fintype I] (J : Subgroup (Perm I)),
  omegaSum J ≤ k * (Fintype.card I : ℝ)

theorem Reduced.mass (h : Reduced G) {k : ℝ} (hk : 0 ≤ k)
    (schreier : Schreier.{u}) (perm : PermutationBound.{u} k) :
    omegaSum G ≤ (1+k)*omegaSum (socle G) := by
  rw [h.above schreier,add_mul,one_mul]
  exact add_le_add le_rfl ((perm _ _).trans (mul_le_mul_of_nonneg_left h.count hk))

end QIso.Factors
