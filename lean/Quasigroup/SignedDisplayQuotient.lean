import Quasigroup.SignedDisplay

/-! Push slot witnesses through arbitrary equivariant quotients.
No lift or invariant complement of the discarded rows is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor Module Gluing
attribute [local instance] Tensor.diagonal
universe u v w r l i j t
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
  {G : Type u} [Group G] {X : Type w} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type r} [AddCommGroup Y] [DistribMulAction G Y]
  {M : Type t} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]

variable {A : Type i} [AddCommGroup A] [DistribMulAction G A]
  {B : Type j} [AddCommGroup B] [DistribMulAction G B]

def chain (q : Onto G X Y) (r : Onto G Y A) : Onto G X A where
  fn := r.fn.comp q.fn
  onto := r.onto.comp q.onto
  law g x := by simp only [AddMonoidHom.comp_apply,q.law,r.law]

def Source.quotient (J : Source.{u,v,w,r} p G X Y m) (a : Onto G X A) (b : Onto G Y B) :
    Source.{u,v,i,j} p G A B m := by
  cases J with
  | single h top half size bound q r =>
    exact .single h top half size bound (chain q a) (chain r b)
  | joint h h' u v top f f' e e' c c' q r =>
    exact .joint h h' u v top f f' e e' c c' (chain q a) (chain r b)

variable [Module (ZMod p) X] [Module (ZMod p) Y]

def FixedPart.project (A : FixedPart p G X) : letI := above A.E A.stable
    Onto G X (X ⧸ A.E) := by
  letI := above A.E A.stable
  exact ⟨A.E.mkQ.toAddMonoidHom,A.E.mkQ_surjective,upper_eq _ _⟩

def FixedPart.zero (p : ℕ) [Fact p.Prime] (G X : Type*) [Group G] [AddCommGroup X]
    [DistribMulAction G X] [Module (ZMod p) X] : FixedPart p G X where
  E := ⊥
  fix g x h := by rw [show x = 0 from h,smul_zero]

def Source.display (J : Source.{u,v,w,r} p G X Y m) : Display.{u,v,w,r} p G X Y m :=
  let A := FixedPart.zero p G X
  let B := FixedPart.zero p G Y
  letI := above A.E A.stable
  letI := above B.E B.stable
  ⟨A,B,J.quotient A.project B.project⟩

end QIso.Signed
