import Quasigroup.JointMinimalOrbit

/-! Every ambient orbit of a nonzero vector spans the full space.
A proper minimum orbit span therefore has a disjoint translate. -/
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


theorem Irreducible.full (r : Q.Irreducible) (s : Stable ⊤ U)
    (hx : x ∈ U) (nz : x ≠ 0) : U = ⊤ := by
  by_contra t
  exact r ⟨U,s,fun e => nz (show x ∈ (⊥ : Submodule (ZMod p) Q.X) from e ▸ hx),t⟩

theorem Irreducible.spans (r : Q.Irreducible) (nz : x ≠ 0)
    (covers : ∀ g : Q.G, g • x ∈ U) : U = ⊤ := by
  let W : Submodule (ZMod p) Q.X :=
    { carrier := {z | ∀ g : Q.G, g • z ∈ U}
      zero_mem' := fun g => by rw [smul_zero]; exact U.zero_mem
      add_mem' := fun a b g => by rw [smul_add]; exact U.add_mem (a g) (b g)
      smul_mem' := fun c z a g => by
        change operator p Q.X g (c • z) ∈ U
        rw [map_smul]
        exact U.smul_mem c (a g) }
  have f : W = ⊤ := r.full (U := W) (by
    intro h z hz g
    change g • (h.val • z) ∈ U
    rw [← mul_smul]
    exact hz _) covers nz
  apply eq_top_iff.mpr
  intro y hy
  have m : y ∈ W := f.symm ▸ hy
  simpa only [one_smul] using m 1

theorem MinHull.double (d : MinHull H x) (r : Q.Irreducible) (n : H.Normal)
    (proper : hull H x ≠ ⊤) : 2 * dim (hull H x) ≤ Q.a := by
  obtain ⟨g,miss⟩ : ∃ g : Q.G, g • x ∉ hull H x := by
    by_contra! all
    exact proper (r.spans d.1 all)
  have e := (hull H x).finrank_sup_add_finrank_inf_eq (hull H (g • x))
  rw [(d.move n g).apart hull_stable miss,Submodule.finrank_eq_zero.mpr rfl,add_zero] at e
  change _ = dim (hull H x) + dim (hull H (g • x)) at e
  rw [hull_rank n,← two_mul] at e
  rw [←e]
  exact Submodule.finrank_le _

end QIso.Tensor.Problem
