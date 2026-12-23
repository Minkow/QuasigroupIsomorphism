import Quasigroup.JointFreeOrbit
import Quasigroup.JointAllSmall

/-! A single test on the original action suffices for repeated
constituents. A normal quasisimple image of order greater than the slot
has to act irreducibly if the ambient test failed. -/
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

theorem MaxHull.injective (d : MaxHull (Q.preimage R) x) (r : Q.Irreducible)
    (n : R.Normal) (q : Quasi R) (pos : 0 < Q.a)
    (proper : hull (Q.preimage R) x ≠ ⊤) : Function.Injective (fun c : R => c.val.val x) := by
  obtain ⟨y,e⟩ := chooseMin (Q.preimage R) pos
  obtain ⟨t,miss⟩ : ∃ t : Q.G, t • y ∉ hull (Q.preimage R) x := by
    by_contra! all
    exact proper (r.spans e.1 all)
  intro a b eq
  obtain ⟨g,rfl⟩ := marginal_onto R a
  obtain ⟨h,rfl⟩ := marginal_onto R b
  have fix : (g⁻¹*h) • x = x := by
    rw [mul_smul,inv_smul_eq_iff]
    exact eq.symm
  have f := d.regular r n q (e.move (n.comap Q.singleMap) t) miss _ fix
  rw [map_mul,map_inv,inv_mul_eq_one] at f
  exact f

theorem MaxHull.spans (d : MaxHull (Q.preimage R) x) (r : Q.Irreducible)
    (n : R.Normal) (q : Quasi R) (pos : 0 < Q.a) (big : p^Q.a < Nat.card R) :
    hull (Q.preimage R) x = ⊤ := by
  by_contra small
  have e := Nat.card_le_card_of_injective _ (d.injective r n q pos small)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := Q.X),
    show Nat.card (ZMod p) = p by rw [Nat.card_eq_fintype_card,ZMod.card]] at e
  exact big.not_ge e

theorem NoSplit.normal_irreducible (h : NoSplit (⊤ : Subgroup Q.G)) (r : Q.Irreducible)
    (n : R.Normal) (q : Quasi R) (pos : 0 < Q.a) (big : p^Q.a < Nat.card R) :
    ¬ Reducible (Q.preimage R) p Q.X := by
  intro red
  obtain ⟨x,d⟩ := chooseMax (Q.preimage R)
  have u := h.all_short r (n.comap Q.singleMap) pos red x
  rw [d.spans r n q pos big,dim] at u
  have e : finrank (ZMod p) (⊤ : Submodule (ZMod p) Q.X) = Q.a := by simp [a]
  rw [e] at u
  omega

end QIso.Tensor.Problem
