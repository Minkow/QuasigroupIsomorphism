import Quasigroup.JointFullHull

/-! Projections along invariant complements commute with the normal
subgroup. Consequently the largest full hull must be the entire space. -/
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


local notation "Lin" => Module.End

def ontoFirst (d : IsCompl U V) : Lin (ZMod p) Q.X :=
  LinearMap.ofIsCompl d U.subtype 0

theorem ontoFirst_left (d : IsCompl U V) (h : x ∈ U) : ontoFirst d x = x :=
  LinearMap.ofIsCompl_left_apply d (φ := U.subtype) (ψ := 0) ⟨x,h⟩

theorem ontoFirst_right (d : IsCompl U V) (h : x ∈ V) : ontoFirst d x = 0 :=
  LinearMap.ofIsCompl_right_apply d (φ := U.subtype) (ψ := 0) ⟨x,h⟩

theorem decompose (d : IsCompl U V) (x : Q.X) : ∃ a ∈ U, ∃ b ∈ V, a+b = x :=
  Submodule.mem_sup.mp (show x ∈ U ⊔ V by rw [d.sup_eq_top]; trivial)

theorem equivariant_projection (d : IsCompl U V) (u : Stable H U) (v : Stable H V) :
    Intertwines H (ontoFirst d) := by
  intro g z
  obtain ⟨a,ha,b,hb,rfl⟩ := decompose d z
  rw [smul_add,map_add,map_add,ontoFirst_left d (u g a ha),ontoFirst_right d (v g b hb),
    ontoFirst_left d ha,ontoFirst_right d hb,add_zero,add_zero]

theorem full_cyclic (r : Q.Irreducible) (n : H.Normal) (pos : 0 < Q.a) :
    ∃ x, fullHull H x = ⊤ := by
  obtain ⟨x,best⟩ := Finite.exists_max (fun x : Q.X => dim (fullHull H x))
  refine ⟨x,?_⟩
  obtain ⟨W,s,d⟩ := (full_stable (x := x) (H := H)).action.complement r n pos
  have thin (z : Q.X) (hz : z ∈ W) : z ∈ fullHull H x := by
    have mem : x ∈ fullHull H (x+z) := by
      have b := full_stable.algebra _ (equivariant_projection d full_stable.action s)
        _ (self_full (H := H) (x := x+z))
      rw [map_add,ontoFirst_left d self_full,ontoFirst_right d hz,add_zero] at b
      exact b
    have le := full_le full_stable mem
    have eq := Submodule.eq_of_le_of_finrank_eq le
      (le_antisymm (Submodule.finrank_mono le) (best _))
    rw [eq]
    simpa only [add_sub_cancel_left] using (fullHull H (x+z)).sub_mem self_full mem
  exact eq_top_iff.mpr (d.sup_eq_top.ge.trans (sup_le le_rfl thin))

end QIso.Tensor.Problem
