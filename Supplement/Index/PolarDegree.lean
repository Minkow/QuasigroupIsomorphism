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

theorem count {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    let l := (finrank K V-1)/2 - 2
    let q := Nat.card K
    (q^l-1)*q*q^l ≤ Nat.card X := by
  letI := Implementer.finiteLinear K V
  let n := (finrank K V - 1)/2
  have m : 3 ≤ n := by unfold n; omega
  let a : Fin n := ⟨0,by omega⟩
  have d : Nat.card (ExceptAt a) = n-1 := by rw [except_card,Nat.card_fin]
  haveI : Nontrivial (ExceptAt a) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C⟩ := PolarIndex.chart O n (by unfold n; omega)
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

omit hi in
theorem gain (h : 17 ≤ finrank K V) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    7 * Nat.card K ^ (max 18 (finrank K V) - 5) ≤ 8 * Nat.card X := by
  let l := (finrank K V-1)/2 - 2
  let q := Nat.card K
  have b : 8 ≤ q^l := (show 8 ≤ 2^3 by decide).trans
    ((Nat.pow_le_pow_left (show 2 ≤ q from Finite.one_lt_card) 3).trans
      (Nat.pow_le_pow_right Nat.card_pos (by unfold l; omega)))
  have a : 7 * q^l ≤ 8 * (q^l-1) := by omega
  have r := Nat.mul_le_mul_right (q^l) (Nat.mul_le_mul_right q a)
  rw [mul_assoc 8,mul_assoc 8,mul_assoc 7,mul_assoc 7,←pow_succ,←pow_add] at r
  have t := r.trans (Nat.mul_le_mul_left 8 (count (by omega) ρ k))
  have m : max 18 (finrank K V)-5 ≤ l+1+l := by unfold l; omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos m)).trans t

end QIso.Supplement.Index.Isometric
