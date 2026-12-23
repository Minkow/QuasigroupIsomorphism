import Quasigroup.ProbeTerminal

/-! The joint unsplit case is parameterized entirely by structural data.
Generator equations, detectors and the choice of potential are internal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Module Short Congruence
attribute [local instance] diagonal
universe u v w α β γ κ μ ν
variable {p : ℕ} [Fact p.Prime] {h L m k : ℕ} {Q : Problem.{u,v,w} p} {s : Q.Input}

abbrev Present (pick : Choose.{u,v,w} p m k) (h L : ℕ) :=
  ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m),
    Hard pick Q s f → Hard pick Q.flip s f.flip → Q.Layout s h L

variable {pick : Choose.{u,v,w} p m k} 

def fromPresentation (size : m ≤ h) (D : Present pick h L) : Prepare pick h L :=
  fun _ _ f a b => (D _ _ f a b).prepare ⟨f.1.trans size,f.2.trans size⟩

def structural (size : m ≤ h) (D : Present pick h L) : Terminal pick :=
  terminal (fromPresentation size D)

theorem structural_result (size : m ≤ h) (D : Present pick h L)
    (s : Q.Input) (f : Q.Fits m) (v : Q.M) :
    (recurse pick (structural size D) Q s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (recurse pick (structural size D) Q s f v).reply.val.denotes g :=
  recursive_correct pick (structural size D) Q s f v

end QIso.Tensor.Problem
