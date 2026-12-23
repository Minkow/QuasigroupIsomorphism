import Quasigroup.JointComplements

/-! Close a vector under both a subgroup and its commuting algebra.
Every scalar and endomorphism is over the original prime field. -/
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

def Intertwines (H : Subgroup Q.G) (f : Lin (ZMod p) Q.X) :=
  ∀ (g : H) z, f (g • z) = g • f z

structure BothStable (H : Subgroup Q.G) (U : Submodule (ZMod p) Q.X) : Prop where
  action : Stable H U
  algebra : ∀ f, Intertwines H f → ∀ x ∈ U, f x ∈ U

theorem BothStable.sum (a : BothStable H U) (b : BothStable H V) : BothStable H (U ⊔ V) := by
  refine ⟨a.action.sum b.action,?_⟩
  intro f h z hz
  obtain ⟨x,u,y,v,rfl⟩ := Submodule.mem_sup.mp hz
  exact Submodule.mem_sup.mpr ⟨_,a.algebra f h _ u,_,b.algebra f h _ v,(map_add f x y).symm⟩

def fullHull (H : Subgroup Q.G) (x : Q.X) : Submodule (ZMod p) Q.X where
  carrier := {y | ∀ U : Submodule (ZMod p) Q.X, BothStable H U → x ∈ U → y ∈ U}
  zero_mem' U _ _ := U.zero_mem
  add_mem' a b U s m := U.add_mem (a U s m) (b U s m)
  smul_mem' c _ a U s m := U.smul_mem c (a U s m)

theorem self_full : x ∈ fullHull H x := fun _ _ h => h

theorem full_le (s : BothStable H U) (m : x ∈ U) : fullHull H x ≤ U := fun _ h => h U s m

theorem full_stable : BothStable H (fullHull H x) :=
  ⟨fun g y h U s m => s.action g y (h U s m),
    fun f t y h U s m => s.algebra f t y (h U s m)⟩

theorem full_sum : fullHull H (x+y) ≤ fullHull H x ⊔ fullHull H y :=
  full_le (full_stable.sum full_stable) (Submodule.mem_sup.mpr ⟨_,self_full,_,self_full,rfl⟩)

theorem full_in_algebra (s : Stable H U)
    (h : ∀ f, Intertwines H f → f x ∈ U) : fullHull H x ≤ U := by
  let W : Submodule (ZMod p) Q.X :=
    { carrier := {z | ∀ f, Intertwines H f → f z ∈ U}
      zero_mem' := fun f _ => by rw [map_zero]; exact U.zero_mem
      add_mem' := fun a b f t => by rw [map_add]; exact U.add_mem (a _ t) (b _ t)
      smul_mem' := fun c z a f t => by rw [map_smul]; exact U.smul_mem c (a _ t) }
  have a : BothStable H W := by
    constructor
    · intro g z hz f t
      rw [t g]
      exact s g _ (hz f t)
    intro f hf z hz k hk
    exact hz (k.comp f) (fun g v => by simp only [LinearMap.comp_apply,hf g,hk g])
  exact (full_le a h).trans (fun _ w => w LinearMap.id (fun _ _ => rfl))

end QIso.Tensor.Problem
