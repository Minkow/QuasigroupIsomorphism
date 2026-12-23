import Quasigroup.TensorRecursion

/-! A reference instantiation with no classification input.  The
terminal solver may search an affine orbit of size p^(a*b).
It supplies correctness but can lose the desired time bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

theorem tensorSize (Q : Problem.{u,v,w} p) :
    Nat.card (Q.X ⊗[ZMod p] Q.Y) = p^(Q.a*Q.b) := by
  rw [Nat.card_congr (rows p Q.X Q.Y).toEquiv,Nat.card_fun,Nat.card_fin,
    Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,← pow_mul,
    Nat.mul_comm Q.a Q.b]

theorem coefficientSize (Q : Problem.{u,v,w} p) : Nat.card Q.M ≤ p^(Q.a*Q.b) := by
  letI : Finite (Q.X ⊗[ZMod p] Q.Y) :=
    Finite.of_injective _ (rows p Q.X Q.Y).injective
  exact Q.R.size.trans_eq Q.tensorSize

def orbit (Q : Problem.{u,v,w} p) (v : Q.M) : Q.P.Program v 1 (p^(Q.a*Q.b)) :=
  Q.P.program v (Section.oneLayer Q.G Q.coefficientSize)

def directOrbit (Q : Problem.{u,v,w} p) (s : Q.Input) (v : Q.M) : Q.P.Solution v :=
  (Q.orbit v).compute (fun g L => decide (g ∈ groupOf L)) (fun _ _ => decide_eq_true_iff)
    s.val s.property

theorem directOrbit_size (s : Q.Input) (v : Q.M) :
    (Q.directOrbit s v).val.number ≤ Nat.log2 (Nat.card Q.G) :=
  Patch.program_size _ (Q.orbit v) _ (fun _ _ => decide_eq_true_iff) _ s.property

variable {k m : ℕ}

def fallback (pick : Choose.{u,v,w} p m k) : Terminal pick :=
  fun B t _ _ _ => B.directOrbit t

def firstOnly (p m k : ℕ) [Fact p.Prime] : Choose.{u,v,w} p m k :=
  fun B _ _ _ => B.whole

def reference (s : Q.Input) (f : Q.Fits m) : Q.Run :=
  let pick := firstOnly p m (20*m)
  recurse pick (fallback pick) Q s f

theorem reference_correct (s : Q.Input) (f : Q.Fits m) (v : Q.M) :
    (reference s f v).calls ≤ p^(52*m) ∧
    ∀ g, Q.P.error g = v ↔ (reference s f v).reply.val.denotes g :=
  Q.direct m f.1 f.2 (reference s f) v

end Problem
end QIso.Tensor
