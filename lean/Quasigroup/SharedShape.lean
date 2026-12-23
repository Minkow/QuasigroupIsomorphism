import Quasigroup.SharedPair

/-! A common code handles every ordered pair of positions, including repetitions and both kinds of output. The labels are bounded separately at each chosen target. -/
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

def rel (G : Finset (Cell t → Z)) (F : Cell s → Z) (y : Cell t → Z) (e : Move s t) :=
  y ∈ G ∧ ∀ x, y (e.act x) = F x

theorem rel_active : active (rel G F) G = Panel.allowed G F id := by
  funext e
  exact propext ⟨fun ⟨y,m,_,v⟩ => ⟨y,m,v⟩,fun ⟨y,m,v⟩ => ⟨y,m,m,v⟩⟩

def Coherent (D : J → Ω → Prop) (k : ℕ) (e₀ : Move s t) (f : Ω → Move s t) (e t : Ω) :=
  ∀ i j, Pair D k (Panel.slot e₀ f i) (Panel.slot e₀ f j) e t

def Same (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t) (k : ℕ) :=
  Coherent (rel G F) k e₀ id

theorem top (H : Finset J) (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T) (prime : W ≤ T)
    {a : Ω → Move s t}
    (v : Panel.Every (Restriction.Supported W d n η ζ (active D H)) e₀ a)
    (j : J) :
    Code (D j) ((k*r+k*r)*s.length*s.length) (Coherent D k e₀ a) := by
  rw [← Panel.width]
  apply Code.all
  intro i
  apply Code.all
  intro y
  apply pair_code _ _ H h cap small prime _ (v y)
  obtain ⟨_,_,_,_,_,_,l,_⟩ := v i
  exact (Fintype.card_congr (i.linear e₀).toEquiv).symm.le.trans l.2

theorem table (h : Fits T d r η) (cap : G.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T) (prime : W ≤ T)
    (v : Restriction.Regular G F e₀ n W d η ζ)
    (j : Cell t → Z) :
    Code (rel G F j) ((k*r+k*r)*s.length*s.length) (Same G F e₀ k) := by
  refine top (n := n) (ζ := ζ) G h cap small prime ?_ j
  rw [rel_active]
  exact v

end QIso.Shared

