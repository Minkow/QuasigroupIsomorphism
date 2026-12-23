import Quasigroup.AdicPrime
import Quasigroup.AffineSeries

/-! One solver call per primary digit. No bound on the order of
the digit space occurs in this argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

variable {R : Type v} [AddCommGroup R]
    (σ : G →* Equiv.Perm I)

open Calls Short
variable [Finite G] {T : Set (Fin 3 → G)}

def PrimeSolver (p : ℕ) (T : Set (Fin 3 → G)) :=
  letI := perm σ (ZMod p)
  ∀ {V : Type r} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    Section G (I → ZMod p) V → (∀ s ∈ T, wordAct V s [0,1,2] = 0) →
      Solver G V

def fromFlags {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {b : ℕ} (h : PrimeFlags.{u,w,r} σ p T n b) : PrimeSolver.{u,w,r} σ p T := by
  letI := perm σ (ZMod p)
  intro V _ _ _ R a
  exact byFlag ok (h R a)

variable [DistribMulAction G Y] [Finite Y]
    (S : letI := perm σ R; Section G (I → R) Y)
    (f : ℤ →+ R) (onto : Function.Surjective f)
    (kill : ∀ x : R, p^e • x = 0)

def digits (solver : PrimeSolver.{u,w,r} σ p T)
    (pass : ∀ s ∈ T, wordAct Y s [0,1,2] = 0)
    (P : Patch G Y) (y : Y) {A : G → Prop} (a : Result A n) :
    Result (fun g => A g ∧ P.error g = y) (n+e) := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  have d (x : I → R) : p^e • x = 0 := funext fun i => kill (x i)
  refine series (cut S p) (invariant S p) (descends S p) (begins S p)
    ?_ P y a (ends S p d)
  intro j _
  letI := layerAct S p j
  exact solver (source σ f onto p j S) (fun s m => inherits S p j (pass s m))

end QIso.Adic
