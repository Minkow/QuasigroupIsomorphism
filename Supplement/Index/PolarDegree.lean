import Supplement.Index.PolarShear
import Quasigroup.WittRecover
import Supplement.ProjectiveLaw

/-!
# A lower bound for every faithful permutation action of a polar row

The action is pulled back through the central quotient. A paired
shear prevents the entire subgroup of translations from being
central. The calculation allows two unused ambient dimensions
and two unused hyperbolic pairs. Returning to the first pivot
recovers nearly one more field factor.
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

variable [Finite K] [Finite V] (hi : 7 ≤ finrank K V)
include hi

theorem count_chart {n : ℕ} (m : 3 ≤ n) (C : Chart O n) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    let l := n-2
    let q := Nat.card K
    ((q^l-1)*q+1)*q^l ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  let a : Fin n := ⟨0,by omega⟩
  have d : Nat.card (ExceptAt a) = n-1 := by rw [except_card,Nat.card_fin]
  haveI : Nontrivial (ExceptAt a) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D⟩ := axes C a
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
  have l := Root.degree (D.laws hi) (D.central hi) (D.paired hi) u
  rw [d,Nat.sub_sub] at l
  exact l

theorem count {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    let l := (finrank K V-1)/2 - 2
    let q := Nat.card K
    (q^l-1)*q*q^l ≤ Nat.card X := by
  obtain ⟨C⟩ := PolarIndex.chart O ((finrank K V-1)/2) (by omega)
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (count_chart hi (by omega) C ρ k)

theorem lower {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    Nat.card K ^ (max 2 (finrank K V - 6)) ≤ Nat.card X := by
  let l := (finrank K V-1)/2 - 2
  let q := Nat.card K
  have p : 2 ≤ q := Finite.one_lt_card
  have b : 2 ≤ q^l := p.trans (Nat.le_self_pow (by unfold l; omega) _)
  have z : q^l ≤ (q^l-1)*q :=
    (show q^l ≤ (q^l-1)*2 by omega).trans (Nat.mul_le_mul_left _ p)
  have t := (Nat.mul_le_mul_right (q^l) z).trans (count hi ρ k)
  rw [←pow_add] at t
  exact (Nat.pow_le_pow_right Nat.card_pos (show max 2 (finrank K V-6) ≤ l+l by unfold l; omega)).trans t

end QIso.Supplement.Index.Isometric
