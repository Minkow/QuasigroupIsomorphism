import Quasigroup.SharedNode

/-! Equality of a transported graph and its projected formula suffices for equality of the dependent branch data. A fixed deletion index keeps the child target type independent of the actual move. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Restriction Forecast
variable {U V : Block.{a}} {e e' : Move s t}

abbrev Data (Z : Type b) (t : Shape.{a}) := Σ g : Chart t, Formula Z g.domain

def datum (g : Chart s) (A : Formula Z g.domain) (e : Move s t) : Data Z t :=
  ⟨e.send g,A.push (e.descend g)⟩

theorem pack {g h : Chart t} (A : Formula Z s) {u : Move s g.domain} {v : Move s h.domain}
    (i : g = h) (l : g.domain = t') (m : h.domain = t')
    (c : A.push (rebase l u) = A.push (rebase m v)) :
    (⟨g,A.push u⟩ : Data Z t) = ⟨h,A.push v⟩ := by
  cases i
  subst t'
  rw [show A.push u = A.push v from c]

theorem equal {g : Chart s} {A : Formula Z g.domain}
    (i : e.send g = e'.send g)
    (c : A.push (project e₀ e g) = A.push (project e₀ e' g)) :
    datum g A e = datum g A e' := by
  obtain ⟨l,u⟩ := fixed e₀ e g
  obtain ⟨m,v⟩ := fixed e₀ e' g
  exact pack A i l m (by rw [u,v,c])

def unpack (K : Key (V::t) Z) (a : Fin n → Data Z (V::t)) :=
  Formula.branch K (fun i => (a i).1) (fun i => (a i).2)

theorem branch_eq {K : Key (U::s) Z} {g : Fin n → Chart (U::s)}
    {A : (i : Fin n) → Formula Z (g i).domain} {u v : Move (U::s) t}
    (j : K.push u = K.push v)
    (w : ∀ i, datum (g i) (A i) u = datum (g i) (A i) v) :
    (Formula.branch K g A).push u = (Formula.branch K g A).push v := by
  cases u with
  | cons a e =>
    cases v with
    | cons b f =>
      exact congrArg₂ unpack j (funext w)

end QIso.Shared

