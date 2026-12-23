import Quasigroup.JointGap

/-! No Clifford decomposition is needed. Failure on a normal
subgroup of an irreducible group forces irreducibility on that subgroup. -/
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

theorem NoSplit.restricted (h : NoSplit H) (n : H.Normal) (r : Q.Irreducible) :
    ¬ Reducible H p Q.X := by
  rintro ⟨U,s,lo,hi⟩
  suffices ∀ k, ∀ V : Submodule (ZMod p) Q.X, distance V = k →
      Stable H V → V ≠ ⊥ → V ≠ ⊤ → False from this _ U rfl s lo hi
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V e t u v
    obtain ⟨W,x,y,z,d⟩ := h.closer n r t u v
    exact ih (distance W) (d.trans_eq e) W rfl x y z

theorem equal_scalar (irr : ¬ Reducible H p Q.X) (a b : AddAut Q.X)
    (ca : ∀ (g : H) x, a (g • x) = g • a x)
    (cb : ∀ (g : H) x, b (g • x) = g • b x)
    {x : Q.X} (nz : x ≠ 0) (eq : a x = b x) : a = b := by
  let W := LinearMap.ker (a.toAddMonoidHom.toZModLinearMap p - b.toAddMonoidHom.toZModLinearMap p)
  have mem (z : Q.X) : z ∈ W ↔ a z = b z := sub_eq_zero
  have s : Stable H W := by
    intro g z h
    apply (mem _).mpr
    rw [ca,cb,(mem z).mp h]
  have lo : W ≠ ⊥ := by
    intro e
    exact nz (show x ∈ (⊥ : Submodule (ZMod p) Q.X) from e ▸ (mem _).mpr eq)
  have hi : W = ⊤ := Classical.byContradiction fun t => irr ⟨W,s,lo,t⟩
  exact AddEquiv.ext fun z => (mem z).mp (by rw [hi]; trivial)

end QIso.Tensor.Problem
