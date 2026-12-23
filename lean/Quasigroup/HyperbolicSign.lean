import Quasigroup.HyperbolicPlane
import Mathlib.GroupTheory.Perm.Sign

/-! Every derived isometry induces an even permutation on a preserved level set of the quadratic form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
namespace Small
local notation "q" => quadraticShape K
local notation "a₀" => pos K (0 : Fin 2)
local notation "b₀" => neg K (0 : Fin 2)
local notation "a₁" => pos K (1 : Fin 2)
local notation "b₁" => neg K (1 : Fin 2)

abbrev level (K : Type u) [Field K] := {x : F K // singular x = 1}

def on_level (K : Type u) [Field K] : full (quadraticShape K) (Fin 2) →* Equiv.Perm (level K) where
  toFun g := {
    toFun := fun x => ⟨g.val x.val,((quadratic_iff.mp g.property) _).trans x.property⟩
    invFun := fun x => ⟨g.val⁻¹ x.val,((quadratic_iff.mp ((full _ _).inv_mem g.property)) _).trans x.property⟩
    left_inv := fun _ => Subtype.ext (cancel' _ _)
    right_inv := fun _ => Subtype.ext (cancel _ _) }
  map_one' := by apply Equiv.ext; intro z; rfl
  map_mul' _ _ := by apply Equiv.ext; intro z; rfl

variable [Fintype (level K)] [DecidableEq (level K)]

def parity (K : Type u) [Field K] [Fintype (level K)] [DecidableEq (level K)] : full (quadraticShape K) (Fin 2) →* ℤˣ :=
  Equiv.Perm.sign.comp (on_level K)

theorem even (g : full q (Fin 2)) (m : g.val ∈ OmegaPlus K (Fin 2)) : parity K g = 1 := by
  let W := full q (Fin 2)
  have d : ⁅W,W⁆ ≤ (parity K).ker.map W.subtype := by
    apply Subgroup.commutator_le.mpr
    intro x a y b
    let u : W := ⟨x,a⟩
    let v : W := ⟨y,b⟩
    refine ⟨⁅u,v⁆,?_,rfl⟩
    change parity K ⁅u,v⁆ = 1
    rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
      mul_comm (parity K u) (parity K v),mul_inv_cancel_right,mul_inv_cancel]
  obtain ⟨u,h,r⟩ := d m
  have f : u = g := Subtype.ext r
  exact f ▸ (show parity K u = 1 from h)

end Small

end QIso.Hyperbolic

