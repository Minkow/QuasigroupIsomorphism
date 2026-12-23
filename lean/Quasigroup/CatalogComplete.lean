import Quasigroup.CatalogPackage

/-! An exit or one exact small formula and a reader from which the screened candidate lists are generated. Only the proof of coverage quantifies over genuine transports. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Restriction Forecast

variable (H : Finset J) (g : J → Cell t → Z) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : s.length ≤ T)
    (size : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)
include ρ q cap len size primes divides base sq

theorem complete (F : Cell s → Z) :
    Panel.Signal H F g e₀ p d η ζ ∨ Compiled e₀ p H g F T n d (lengthCap η) := by
  by_cases h : Panel.Signal H F g e₀ p d η ζ
  · exact Or.inl h
  have cfg := q.costs ρ.room.panel
  have win := cfg.window
  have a : (H.image g).card ≤ 2^(prefixBits T/2) := card_image_le.trans cap
  have b := reserve ((by decide : 1 ≤ 2).trans win.types) len a
  have u := start H g p size primes divides h
  obtain ⟨A,v,y,R,l,w⟩ := recurse ρ.room q base sq len b u
  have c := covers e₀ p R A cfg.fits (current b) len
    (fun i => (primes i).trans (Nat.pow_le_pow_right (by decide) q.width))
    (fun i => (size i).2) (transfer e₀ p H g h) v w
  refine Or.inr ⟨A,R,v,y,Formula.correct v,(Formula.expanded y).trans (nodes len),?_,
    l,w,c,total_price e₀ p H g win.types len cap c⟩
  exact (Formula.bounded y).trans ((Restriction.count win base len).trans
    (Nat.pow_le_pow_right (by decide) (ρ.space T q.ceiling)))

end QIso.Catalog

