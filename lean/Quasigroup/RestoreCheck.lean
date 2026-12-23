import Quasigroup.RestoreCarry

/-! Cellwise verification can discard a bad candidate safely. In the completeness direction the candidate evaluation is forced by the source formula and the true change of variables. -/
set_option autoImplicit false
namespace QIso.Restore
universe u v w t
variable {A : Type u} {B : Type w} {Z : Type v}
  {l : List (Entry A Z)} {m : List (Entry B Z)}
  {p f : A → Z} {q h : B → Z} (e : A ≃ B)

variable {e} [DecidableEq A] [DecidableEq B] [DecidableEq Z]

def verify (xs : List A) (l : List (Entry A Z)) (p f : A → Z) :=
  xs.all fun x => decide (run l p x = f x)

variable {xs : List A} {ys : List B}

theorem verification (full : ∀ x, x ∈ xs) :
    verify xs l p f = true ↔ run l p = f := by
  rw [verify,List.all_eq_true]
  simp only [decide_eq_true_eq]
  exact ⟨fun a => funext fun x => a x (full x),fun r x _ => congrFun r x⟩

theorem exact_check (sx : ∀ x, x ∈ xs) (sy : ∀ y, y ∈ ys)
    (r : List.Forall₂ (Correspond e) l m) (v : ∀ x, q (e x) = p x)
    (s : verify xs l p f = true) :
    verify ys m q h = true ↔ ∀ x, h (e x) = f x := by
  rw [verification sy]
  have a := (verification sx).mp s
  refine ⟨fun t => transport r v a t,?_⟩
  intro b
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (maps r v x).trans ((congrFun a x).trans (b x).symm)

end QIso.Restore

