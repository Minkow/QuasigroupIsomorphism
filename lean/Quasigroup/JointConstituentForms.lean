import Quasigroup.JointConstituents

/-! Pull back a reflexive form, its optional quadratic refinement and every required commutator to the original slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

variable {U : Type v} [AddCommGroup U] (ρ : R →* AddAut U)
  {K : Type v} [Field K] [Module K U]
variable (e : Q.X ≃+ U) (t : ∀ g x, e (action R g x) = ρ g (e x))

variable [Module K Q.X] (b : Q.X ≃ₗ[K] U) (B : Sesqui.Form K U) (q : U → K)

def pull : Sesqui.Form K Q.X where
  σ := B.σ
  ε := B.ε
  val x y := B (b x) (b y)
  add x y z := by rw [map_add,B.add]
  scale a x y := by rw [map_smul b,B.scale]
  swap x y := B.swap _ _
  reg x h := b.injective ((B.reg _ (fun y => by
    obtain ⟨z,rfl⟩ := b.surjective y
    exact h z)).trans (map_zero b).symm)

def forward : (Q.X ≃ₗ[K] Q.X) →* (U ≃ₗ[K] U) where
  toFun f := (b.symm.trans f).trans b
  map_one' := by ext u; exact b.apply_symm_apply u
  map_mul' f g := by
    apply LinearEquiv.ext
    intro u
    change b (f (g (b.symm u))) = b (f (b.symm (b (g (b.symm u)))))
    rw [b.symm_apply_apply]

theorem forward_val (f : Q.X ≃ₗ[K] Q.X) (x : Q.X) :
    forward b f (b x) = b (f x) := by
  change b (f (b.symm (b x))) = _
  rw [b.symm_apply_apply]

theorem forward_keeps {f : Q.X ≃ₗ[K] Q.X}
    (k : Allowed (Q := Q) (pull b B).val (q ∘ b) f) :
    isometry B q (forward b f) := by
  constructor
  · intro u v
    obtain ⟨x,rfl⟩ := b.surjective u
    obtain ⟨y,rfl⟩ := b.surjective v
    rw [forward_val,forward_val]
    exact k.1 x y
  intro u
  obtain ⟨x,rfl⟩ := b.surjective u
  rw [forward_val]
  exact k.2 x

theorem marked_transfer (a : q = 0 ∨ (∀ (c : K) x, q (c•x) = c*c*q x) ∧
    ∀ x y, q (x+y) = q x+q y+B x y) :
    (q ∘ b) = (0 : Q.X → K) ∨ (∀ (c : K) x, q (b (c•x)) = c*c*q (b x)) ∧
    ∀ x y, q (b (x+y)) = q (b x)+q (b y)+pull b B x y := by
  rcases a with rfl|⟨sq,ad⟩
  · exact Or.inl rfl
  exact Or.inr ⟨fun c x => by rw [map_smul b,sq],
    fun x y => by rw [map_add,ad]; rfl⟩

end NaturalAction

end QIso.Tensor.Problem
