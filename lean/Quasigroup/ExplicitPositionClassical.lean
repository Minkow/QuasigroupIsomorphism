import Quasigroup.ExplicitPositionForms

/-! The three split families require only field, rank and degree conditions. They can appear alongside special linear factors of other characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
open Parabolic Hyperbolic
namespace Forms
variable (K : Type u) [Field K] [Finite K] (N : Type v) [Fintype N]
    {b : ℝ} {n : ℕ}

def sp (o : (2:K) ≠ 0) (d : Range N K b n) :
    Factor.{max u v,max u v,z} (Sp K N) (space K N) n :=
  factor _ (symplectic o N) d

def omega (d : Range N K b n) :
    Factor.{max u v,max u v,z} (OmegaPlus K N) (space K N) n :=
  factor _ (orthogonal K d.large) d

def su (σ : K ≃+* K) (e : Function.Involutive σ) (t : ∃ x, σ x ≠ x) (d : Range N K b n) :
    Factor.{max u v,max u v,z} (SU N σ e) (space K N) n :=
  factor _ (special_unitary e t d.large) d

theorem sp_arity (o : (2:K) ≠ 0) (d : Range N K b n) :
    (sp.{u,v,z} K N o d).slots = ⌊26880*b+8⌋₊ := rfl

theorem omega_arity (d : Range N K b n) :
    (omega.{u,v,z} K N d).slots = ⌊26880*b+8⌋₊ := rfl

theorem su_arity (σ : K ≃+* K) (e : Function.Involutive σ) (t : ∃ x, σ x ≠ x)
    (d : Range N K b n) :
    (su.{u,v,z} K N σ e t d).slots = ⌊26880*b+8⌋₊ := rfl

end Forms

end QIso.ExplicitPosition

