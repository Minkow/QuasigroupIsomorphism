import Supplement.Index.PolarShear
import Quasigroup.WittRecover
import Supplement.ProjectiveLaw

/-!
# A lower bound for every faithful permutation action of a polar row

The action is pulled back through the central quotient. A paired
shear prevents the entire subgroup of translations from being
central. The calculation allows four unused ambient dimensions
and two unused hyperbolic pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Isometric
open Module Subgroup Recognition Isometry PolarPair
open Polar hiding step
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z : V} {I : Type} {b c d : Bool} {i j k : I}

theorem visible {G : Type u} [Group G] [Nontrivial I]
    {R : Bool → I → K → G} (p : Root.Paired R)
    (a : I) (v : R false a 1 ≠ 1) {X : Type w} [MulAction G X]
    (k : (MulAction.toPermHom G X).ker ≤ center G) : Root.Moves R X := by
  obtain ⟨j,n⟩ := exists_ne a
  obtain ⟨g,_,f,_⟩ := p false false a j n.symm 1
  by_contra h
  unfold Root.Moves at h
  push_neg at h
  have m : R false j 1 ∈ (MulAction.toPermHom G X).ker :=
    Equiv.Perm.ext (h false j 1)
  have e := f 1
  rw [mem_center_iff.mp (k m) g,mul_inv_cancel_right,one_mul] at e
  exact v (mul_left_cancel (e.symm.trans (mul_one _).symm))

variable [Finite K] [Finite V] (hi : 35 < finrank K V)
include hi

theorem degree {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    Nat.card K ^ (finrank K V - 8) ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  let n := Polar.depth K V
  have m : 16 ≤ n := by unfold n Polar.depth; omega
  let a : Fin n := ⟨0,by omega⟩
  have d : Nat.card (ExceptAt a) = n-1 := by rw [except_card,Nat.card_fin]
  haveI : Nontrivial (ExceptAt a) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D⟩ := axes (recover O) a
  let T := Recognition.Derived O
  let π := QuotientGroup.mk' (center T)
  letI := MulAction.compHom X (ρ.comp π)
  have c : (MulAction.toPermHom T X).ker ≤ center T := by
    intro g t
    have p : ρ (π g) = 1 := Equiv.Perm.ext fun x => DFunLike.congr_fun
      (MonoidHom.mem_ker.mp t) x
    exact (QuotientGroup.eq_one_iff g).mp (k (p.trans (map_one _).symm))
  let i := Classical.arbitrary (ExceptAt a)
  have u := visible (D.paired hi) i (D.nonidentity hi false i) c
  apply le_trans _ (Root.degree (D.laws hi) (D.central hi) (D.paired hi) u)
  apply Nat.pow_le_pow_right Nat.card_pos
  rw [d]
  unfold n Polar.depth
  omega

end QIso.Supplement.Index.Isometric
