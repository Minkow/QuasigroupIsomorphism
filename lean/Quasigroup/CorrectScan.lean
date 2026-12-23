import Quasigroup.CorrectTrial
import Quasigroup.CorrectWinner

/-! A concrete integer comparison over the frame space. Only colors that occur in the input need to be tried. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Fintype X] [Module (ZMod n) X]
  {Z : Type w} [DecidableEq Z] {F P : X → Z} {z : Z}

def yes (n r k : ℕ) [NeZero n] [Module (ZMod n) X] (F : X → Z) (x : X) (z : Z) :=
  (univ.filter fun B : Fin r → X =>
    trial (fun a : Address n r => F (x+sample a B)) z k = true).card

def output (n r k : ℕ) [NeZero n] [Module (ZMod n) X] (F : X → Z) (x : X) :=
  (univ.image F).filter fun z => Fintype.card (Fin r → X) < 2 * yes n r k F x z

theorem scan (x : X) :
    Fintype.card (Fin r → X) < 2 * yes n r k F x z ↔ Wins n r k F x z := by
  let g (B : Fin r → X) := trial (fun a : Address n r => F (x+sample a B)) z k = true
  have h : g = supports n k F x z :=
    funext fun _ => propext (trial_iff _ _)
  unfold Wins
  rw [← h,count]
  rfl

omit [DecidableEq Z] in
theorem appears (sq : Squarefree n) (u : Long n r k) (x : X) (h : Wins n r k F x z) :
    ∃ y, F y = z := by
  obtain ⟨B,v,_⟩ := clash h h
  obtain ⟨a,_,b⟩ := realized sq u v
  exact ⟨x+sample a B,b⟩

theorem output_iff (sq : Squarefree n) (u : Long n r k) (x : X) :
    z ∈ output n r k F x ↔ Wins n r k F x z := by
  rw [output,mem_filter,scan]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨y,t⟩ := appears sq u x h
  exact mem_image.mpr ⟨y,mem_univ _,t⟩

end QIso.Correct

