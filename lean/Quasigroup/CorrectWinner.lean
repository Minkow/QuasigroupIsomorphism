import Quasigroup.CorrectSample
import Quasigroup.CorrectMajority

/-! Strict majority recovery at every point, including erroneous entries. Correctness does not require that a presentation be provided to the rule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Module (ZMod n) X]
  {Y : Type v} [AddCommGroup Y] [Module (ZMod n) Y]
  {Z : Type w}

open Fourier Energy
variable [Fintype X] {F P : X → Z} {z : Z}
variable (sq : Squarefree n) (u : Long n r k)

def supports (n k : ℕ) [Module (ZMod n) X] (F : X → Z) (x : X) (z : Z) (B : Fin r → X) :=
  Ballot (fun a : Address n r => F (x+sample a B)) k z

def Wins (n r k : ℕ) [Module (ZMod n) X] (F : X → Z) (x : X) (z : Z) :=
  Most (supports (r := r) n k F x z)

include sq u in
theorem sole {z' : Z} {x : X} (v : Wins n r k F x z) (w : Wins n r k F x z') :
    z = z' := by
  obtain ⟨B,t,b⟩ := clash v w
  exact single_color sq u t b

omit [Fintype X] [NeZero n] in
theorem honest (h : Rep n k P) (x : X) (B : Fin r → X)
    (b : ¬spoiled n F P x B) : supports n k F x (P x) B := by
  have e : ∀ a : Address n r, Primitive a → F (x+sample a B) = P (x+sample a B) := by
    intro a t
    exact Eq.symm (Classical.byContradiction fun y => b ⟨a,t,y⟩)
  have w := complete (pull h x B) e
  simpa only [sample,Pi.zero_apply,zero_smul,sum_const_zero,add_zero] using w

theorem winner (h : Rep n k P) (small : 2 * ((n:ℝ)^r * error F P) < 1) (x : X) :
    Wins n r k F x (P x) :=
  elect ((mul_le_mul_of_nonneg_left (spoiled_le (r := r) (n := n) (F := F) (P := P) x)
    (by norm_num : (0:ℝ) ≤ 2)).trans_lt small) (honest h x)

def recover (n r k : ℕ) [Module (ZMod n) X] (F : X → Z) (x : X) :=
  if h : ∃ z, Wins n r k F x z then h.choose else F x

include sq u in
theorem result (h : Rep n k P) (small : 2 * ((n:ℝ)^r * error F P) < 1) :
    recover n r k F = P := by
  funext x
  have b := winner h small x
  have a : ∃ z, Wins n r k F x z := ⟨_,b⟩
  rw [recover,dif_pos a]
  exact sole sq u a.choose_spec b

end QIso.Correct

