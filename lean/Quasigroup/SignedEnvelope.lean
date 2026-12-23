import Quasigroup.SignedParallel
import Quasigroup.SignedCoreIndex

/-! A concrete frame and the cohomology of the square suffice to
compile a congruence call. No decomposition of the coefficient module is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing Gluing Gluing.Patch Tensor
attribute [local instance] diagonal
universe u v w t l r m i j
variable {G : Type w} [Group G] {X : Type t} [AddCommGroup X]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [DistribMulAction G X]
    {δ : Type i} {d b n c : ℕ}

structure Envelope (p : ℕ) [Fact p.Prime] (G X δ : Type*) [Group G] [AddCommGroup X]
    [Module (ZMod p) X] [DistribMulAction G X] (d : ℕ) where
  frame : Static (ZMod p) X δ
  faithful : ∀ g : G, (∀ x : X, g • x = x) → g = 1
  contains : ∀ g, action p G X g ∈ frame.group
  price : (action p G X).range.relIndex frame.group ≤ d
  square : HOneZero G (X ⊗[ZMod p] X)

namespace Envelope
variable (D : Envelope p G X δ d)
include D

theorem inj : Function.Injective (action p G X) := by
  intro g h eq
  apply inv_mul_eq_one.mp
  apply D.faithful
  intro x
  rw [mul_smul,inv_smul_eq_iff]
  exact DFunLike.congr_fun (congrArg Units.val eq.symm) x

theorem forms [FiniteDimensional (ZMod p) X] (ι : Type*) :
    letI := Congruence.Frame.act (action p G X) ι
    HOneZero G (Forms (ZMod p) X ι) := by
  letI := Congruence.Frame.act (action p G X) ι
  exact Ordinary.forms_vanish D.frame.J (fun g => (D.contains g).1.1) (action p G X)
    (MonoidHom.id G) (fun _ _ => rfl) Function.surjective_id D.square

omit D in
def reindex (E : Envelope p G X δ d) {ε : Type j} (e : ε ≃ δ) : Envelope p G X ε d := by
  let B : Static (ZMod p) X ε := ⟨E.frame.J,E.frame.fixed ∘ e,Fin.elim0⟩
  have a : B.group = E.frame.group := by
    ext g
    constructor
    · rintro ⟨⟨m,q⟩,_⟩
      refine ⟨⟨m,?_⟩,fun i => Fin.elim0 i⟩
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact q j
    rintro ⟨⟨m,q⟩,_⟩
    exact ⟨⟨m,fun i => q (e i)⟩,fun i => Fin.elim0 i⟩
  exact ⟨B,E.faithful,by rw [a]; exact E.contains,by rw [a]; exact E.price,E.square⟩

end Envelope

end QIso.Signed
