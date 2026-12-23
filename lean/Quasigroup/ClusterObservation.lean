import Quasigroup.ClusterTranslate

/-! Count all relation values at the named inputs. No unknown slope enters the observable set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {I : Type w} [Fintype I] {J : Type t} [Fintype J]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
  {B : I → X →+ Y} {R : ℕ}
variable {b : ℕ} (T : X → Finset Y)

def observed (p : ℕ) [Fact p.Prime] (x : J → X) (a : I → X) : Finset Y :=
  univ.biUnion fun z : I × (J → ZMod p) => T (a z.1 + box x z.2)

def generated (p : ℕ) [Fact p.Prime] (x : J → X) (a : I → X) :=
  AddSubgroup.closure (↑(observed T p x a) : Set Y)

omit [Module (ZMod p) Y] [AddCommGroup Y] in
theorem count_observed {w : ℕ} (h : ∀ z, (T z).card ≤ w)
    (p : ℕ) [Fact p.Prime] (x : J → X) (a : I → X) :
    (observed T p x a).card ≤ Fintype.card I * p^Fintype.card J*w := by
  refine (card_biUnion_le_card_mul _ _ w fun _ _ => h _).trans_eq ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fun,ZMod.card]

omit [Module (ZMod p) Y] in
theorem included (x : J → X) (a : I → X) (i : I) (z : J → ZMod p)
    {y : Y} (hy : y ∈ T (a i + box x z)) : y ∈ generated T p x a :=
  AddSubgroup.subset_closure (mem_biUnion.mpr ⟨(i,z),mem_univ _,hy⟩)

variable [Fintype Y] {x : J → X}

theorem product_bound (detect : Detects p B x) (a : I → X) (c : I → Y)
    (S : I → Finset (J → ZMod p))
    (ok : ∀ i, ∀ z ∈ S i, B i (a i + box x z) + c i ∈ T (a i + box x z))
    (many : ∀ i, p^Fintype.card J ≤ b*(S i).card) :
    p^(Fintype.card J * Fintype.card I) ≤ b^Fintype.card I * Nat.card (generated T p x a) := by
  let g : (∀ i, ↥(S i)) → generated T p x a := fun z =>
    ⟨total B x a c (fun i => (z i).val),
      AddSubgroup.sum_mem _ (fun i _ => included T x a i _ (ok i _ (z i).property))⟩
  have hg : Function.Injective g := by
    intro u v e
    have eq : (fun i => (u i).val) = (fun i => (v i).val) :=
      detect a c (congrArg Subtype.val e)
    exact funext fun i => Subtype.ext (congrFun eq i)
  have r := Nat.card_le_card_of_injective g hg
  rw [Nat.card_pi] at r
  have d (i : I) : Nat.card ↥(S i) = (S i).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp_rw [d] at r
  have t := prod_le_prod' (s := univ) (fun i _ => many i)
  rw [prod_const,prod_mul_distrib,prod_const,card_univ,← pow_mul] at t
  exact t.trans (Nat.mul_le_mul_left _ r)

end QIso.Cluster

