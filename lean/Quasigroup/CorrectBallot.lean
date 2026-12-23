import Quasigroup.CorrectMeet

/-! A ballot only checks one joint fibre. It does not search over scalar dictionaries. Its color is unique even on a corrupted input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


variable {Z : Type w} {F P : Address n r → Z} {z z' : Z}

def Ballot (F : Address n r → Z) (k : ℕ) (z : Z) :=
  ∃ q : Fin k → Address n r → ZMod n, (∀ i, Degree 2 (q i)) ∧
    ∀ a, Primitive a → (∀ i, q i a = q i 0) → F a = z

theorem single_color (sq : Squarefree n) (u : Long n r k)
    (b : Ballot F k z) (c : Ballot F k z') : z = z' := by
  obtain ⟨q,v,h⟩ := b
  obtain ⟨s,w,j⟩ := c
  obtain ⟨a,p,x,y⟩ := meet sq u v w
  exact (h a p x).symm.trans (j a p y)

theorem realized (sq : Squarefree n) (u : Long n r k) (b : Ballot F k z) :
    ∃ a, Primitive a ∧ F a = z := by
  obtain ⟨q,v,h⟩ := b
  obtain ⟨a,p,x,_⟩ := meet sq u v v
  exact ⟨a,p,h a p x⟩

omit [NeZero n] in
theorem complete (h : Rep n k P) (b : ∀ a, Primitive a → F a = P a) :
    Ballot F k (P 0) := by
  obtain ⟨q,v,c⟩ := h
  exact ⟨q,v,fun a p y => (b a p).trans (c a 0 y)⟩

theorem correct (sq : Squarefree n) (u : Long n r k)
    (h : Rep n k P) (b : ∀ a, Primitive a → F a = P a) :
    Ballot F k z ↔ z = P 0 := by
  have e := complete h b
  exact ⟨fun v => single_color sq u v e,fun j => j.symm ▸ e⟩

end QIso.Correct

