import Quasigroup.CorrectCheck
import Quasigroup.CorrectBallot

/-! The executable local test tries coefficient arrays, tests validity, and compares the one requested color on primitive positions of the joint zero fibre. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


abbrev Batch (n r k : ℕ) := Fin k → Coeff n r

instance primitiveTest (a : Address n r) : Decidable (Primitive a) := by
  unfold Primitive
  infer_instance

variable {Z : Type w} (F : Address n r → Z) (z : Z)

def Pass (C : Batch n r k) :=
  (∀ i, Valid (C i)) ∧
    ∀ a : Address n r, Primitive a → (∀ i, read (C i) a = read (C i) 0) → F a = z

instance passTest [DecidableEq Z] (C : Batch n r k) : Decidable (Pass F z C) := by
  unfold Pass
  infer_instance

theorem sound {C : Batch n r k} (h : Pass F z C) : Ballot F k z :=
  ⟨fun i => read (C i),fun i => valid_degree (h.1 i),h.2⟩

theorem encode (b : Ballot F k z) : ∃ C : Batch n r k, Pass F z C := by
  obtain ⟨q,u,h⟩ := b
  refine ⟨fun i => store (q i),fun i => store_valid (u i),?_⟩
  intro a p v
  apply h a p
  intro i
  have t := v i
  rw [rebuild (u i),rebuild (u i),sub_self,sub_eq_zero] at t
  exact t

variable [DecidableEq Z]

def trial (k : ℕ) : Bool := decide (∃ C : Batch n r k, Pass F z C)

theorem trial_iff : trial F z k = true ↔ Ballot F k z := by
  rw [trial,decide_eq_true_eq]
  exact ⟨fun ⟨_,h⟩ => sound F z h,encode F z⟩

end QIso.Correct

