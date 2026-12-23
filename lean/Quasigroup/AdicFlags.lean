import Quasigroup.AdicDepth
import Quasigroup.FlagPullback

/-! Reconstruct the complete flag from separate flags on the
prime layers. Their lengths add, even on degenerate steps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Tensor Gluing
universe u v w r
variable {G : Type u} [Group G] {I : Type w}
    {X : Type v} [AddCommGroup X] {Y : Type r} [AddCommGroup Y]
    {p n e j : ℕ}

variable [DistribMulAction G X] [DistribMulAction G Y]
    {D E T : AddSubgroup X} {m b : ℕ}

theorem append (h : Stages G b D E n) (k : Stages G b E T m) : Stages G b D T (m+n) := by
  induction h with
  | same => exact k
  | extend d le price _ ih => exact .extend d le price (ih k)

variable (S : Section G X Y) (p j : ℕ)

def Refined (n b : ℕ) : Prop :=
  letI := layerAct S p j
  Stages G b (⊥ : AddSubgroup (Layer S p j)) ⊤ n

theorem interval (h : Refined S p j n b) :
    Stages G b (cut S p (j+1)) (cut S p j) n := by
  letI := layerAct S p j
  have d := (toLayer S p j).interval h
  rwa [toLayer,Section.kernel_eq _ _ (descends S p j),Section.domain_eq] at d

open Finset
variable {p} (length : ℕ → ℕ)

theorem join (h : ∀ j < e, Refined S p j (length j) b) :
    Stages G b (cut S p e) ⊤ (∑ j ∈ range e, length j) := by
  induction e with
  | zero => rw [begins,range_zero,sum_empty]; exact .same
  | succ e ih =>
    rw [sum_range_succ]
    exact append (interval _ _ _ (h e (Nat.lt_succ_self _)))
      (ih (fun j t => h j (Nat.lt_succ_of_lt t)))

theorem rebuild (kill : ∀ x : X, p^e • x = 0)
    (h : ∀ j < e, Refined S p j (length j) b) :
    Stages G b (⊥ : AddSubgroup Y) ⊤ (∑ j ∈ range e, length j) := by
  have r := join S length h
  rwa [ends S p kill] at r

end QIso.Adic
