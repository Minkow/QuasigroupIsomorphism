import Quasigroup.RestoreCarry

/-! A second transport rule permits arbitrary order and multiplicities. It requires checking every restriction against the actual table on both sides. -/
set_option autoImplicit false
namespace QIso.Restore
universe u v w t
variable {A : Type u} {B : Type w} {Z : Type v}
  {l : List (Entry A Z)} {m : List (Entry B Z)}
  {p f : A → Z} {q h : B → Z} (e : A ≃ B)

variable {e}

theorem value_at {g : Entry A Z} {k : Entry B Z} (a : g.Correct f) (b : k.Correct h)
    (v : Correspond e g k) {x : A} (w : g.Hit x) : h (e x) = f x := by
  obtain ⟨r,t⟩ := decisions v x
  have u := r.mpr w
  unfold Entry.Hit at w u
  rw [b,a,u,w] at t
  exact t

theorem unordered (s : Sound l f) (t : Sound m h)
    (c : Catches l p f) (d : Catches m q h)
    (r : ∀ g ∈ l, ∃ k ∈ m, Correspond e g k)
    (w : ∀ k ∈ m, ∃ g ∈ l, Correspond e g k)
    (v : ∀ x, (∀ g ∈ l, ¬g.Hit x) → q (e x) = p x)
    (x : A) : h (e x) = f x := by
  by_cases a : ∃ g ∈ l, g.Hit x
  · obtain ⟨g,i,j⟩ := a
    obtain ⟨k,u,o⟩ := r g i
    exact value_at (s g i) (t k u) o j
  have b : ∀ g ∈ l, ¬g.Hit x := fun g i j => a ⟨g,i,j⟩
  have p₁ : p x = f x := Classical.byContradiction (fun z => a (c x z))
  have q₁ : q (e x) = h (e x) := by
    by_contra z
    obtain ⟨k,i,j⟩ := d _ z
    obtain ⟨g,u,o⟩ := w k i
    exact b g u ((decisions o x).1.mp j)
  exact q₁.symm.trans ((v x b).trans p₁)

end QIso.Restore

