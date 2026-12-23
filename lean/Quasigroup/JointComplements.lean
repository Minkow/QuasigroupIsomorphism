import Quasigroup.JointCover
import Mathlib.LinearAlgebra.Projection

/-! Every invariant subspace for the normal subgroup has an
invariant complement. Greedily add translates of a minimum cyclic span. -/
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


theorem grow_apart {D : Submodule (ZMod p) Q.X} (a : U ⊓ V = ⊥)
    (b : (U ⊔ V) ⊓ D = ⊥) : U ⊓ (V ⊔ D) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨v,hv,z,hz,e⟩ := Submodule.mem_sup.mp hx.2
  have s : z ∈ U ⊔ V := by
    rw [eq_sub_of_add_eq' e]
    exact (U ⊔ V).sub_mem (Submodule.mem_sup_left hx.1) (Submodule.mem_sup_right hv)
  have ze : z = 0 := by
    have q : z ∈ (U ⊔ V) ⊓ D := ⟨s,hz⟩
    rw [b] at q
    exact q
  rw [ze,add_zero] at e
  have q : x ∈ U ⊓ V := ⟨hx.1,e ▸ hv⟩
  rw [a] at q
  exact q

theorem Stable.complement (s : Stable H U) (r : Q.Irreducible) (n : H.Normal)
    (pos : 0 < Q.a) : ∃ W, Stable H W ∧ IsCompl U W := by
  let F := {V : Submodule (ZMod p) Q.X // Stable H V ∧ U ⊓ V = ⊥}
  haveI : Finite (Submodule (ZMod p) Q.X) :=
    Finite.of_injective (fun L => (L : Set Q.X)) SetLike.coe_injective
  haveI : Finite F := by unfold F; infer_instance
  haveI : Nonempty F := by
    refine ⟨⟨⊥,?_,inf_bot_eq _⟩⟩
    intro g z e
    rw [show z = 0 from e,smul_zero]
    rfl
  obtain ⟨⟨W,st,d⟩,best⟩ := Finite.exists_max (fun T : F => dim T.val)
  refine ⟨W,st,⟨disjoint_iff.mpr d,codisjoint_iff.mpr ?_⟩⟩
  by_contra fail
  obtain ⟨y,l⟩ := chooseMin H pos
  obtain ⟨g,miss⟩ : ∃ g : Q.G, g • y ∉ U ⊔ W := by
    by_contra! all
    exact fail (r.spans l.1 all)
  have ne := (l.move n g).apart (s.sum st) miss
  have k := best ⟨_,st.sum hull_stable,grow_apart d ne⟩
  have lt : W < W ⊔ hull H (g • y) :=
    lt_of_le_not_ge le_sup_left fun v =>
      miss (Submodule.mem_sup_right (v (Submodule.mem_sup_right self_hull)))
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge k

end QIso.Tensor.Problem
