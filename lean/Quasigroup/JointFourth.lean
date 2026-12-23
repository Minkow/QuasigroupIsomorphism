import Quasigroup.JointRegular
import Quasigroup.JointFreeOrbit

/-! A reducible normal image has a regular orbit inside a subspace
of rank strictly below one quarter. Thus the fourth power of its order is
strictly smaller than the slot, uniformly over all normal images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}

open Subgroup Moving
variable {R : Subgroup Q.Marginal}

theorem MaxHull.faithful (d : MaxHull (Q.preimage R) x) (h : NoSplit (⊤ : Subgroup Q.G))
    (r : Q.Irreducible) (n : R.Normal) (pos : 0 < Q.a)
    (red : Reducible (Q.preimage R) p Q.X) :
    Function.Injective (fun c : R => c.val.val x) := by
  intro a b eq
  obtain ⟨g,rfl⟩ := marginal_onto R a
  obtain ⟨t,rfl⟩ := marginal_onto R b
  have fix : (g⁻¹*t) • x = x := by
    rw [mul_smul,inv_smul_eq_iff]
    exact eq.symm
  have f := marginal_identity (g⁻¹*t)
    (d.regular_modulo_kernel h r (n.comap Q.singleMap) pos red fix)
  rw [map_mul,map_inv,inv_mul_eq_one] at f
  exact f

theorem NoSplit.fourth (h : NoSplit (⊤ : Subgroup Q.G)) (r : Q.Irreducible)
    (n : R.Normal) (pos : 0 < Q.a) (red : Reducible (Q.preimage R) p Q.X) :
    (Nat.card R)^4 < p^Q.a := by
  obtain ⟨x,d⟩ := chooseMax (Q.preimage R)
  let W := hull (Q.preimage R) x
  have all (a : R) : a.val.val x ∈ W := by
    obtain ⟨g,rfl⟩ := marginal_onto R a
    exact hull_stable g x self_hull
  let code := fun a : R => (⟨_,all a⟩ : W)
  have inj : Function.Injective code :=
    fun _ _ e => d.faithful h r n pos red (congrArg Subtype.val e)
  have price := Nat.card_le_card_of_injective _ inj
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W),
    show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at price
  apply (Nat.pow_le_pow_left price 4).trans_lt
  rw [←pow_mul,mul_comm]
  exact (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mpr
    (h.all_short r (n.comap Q.singleMap) pos red x)

theorem Base.normal_dichotomy {k : ℕ} (stage : Q.Base k) (n : R.Normal) :
    (Nat.card R)^4 < p^Q.a ∨ ¬ Reducible (Q.preimage R) p Q.X :=
  or_iff_not_imp_right.mpr fun bad =>
    NoSplit.fourth stage.rigid stage.irr n stage.pos (not_not.mp bad)

end QIso.Tensor.Problem
