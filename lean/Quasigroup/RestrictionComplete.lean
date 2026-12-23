import Quasigroup.RestrictionSize

/-! A complete table has a small exact formula unless one slot admits an exit. The same formula tests arbitrary proposed changes of basis on every target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}

def Compact (F : Cell s → Z) (T n d : ℕ) :=
  ∃ A : Formula Z s, A.Valid F ∧ A.Budget (fan T) (budget d+1) n ∧
    A.evaluate = F ∧ A.nodes ≤ 2^(17*T^6) ∧ A.cost ≤ 2^footprint d ∧
    ∀ (t : Shape.{u}) (e : Move s t) (y : Cell t → Z),
      (A.push e).evaluate = y ↔ ∀ x, y (e.act x) = F x

structure Enough (d : ℕ) : Prop where
  room : GraphCover.Room d
  space : Storage d

theorem enough : ∀ᶠ d : ℕ in atTop, Enough d := by
  filter_upwards [GraphCover.room,storage] with d u v
  exact ⟨u,v⟩

variable (H : Finset J) (g : J → Cell t → Z) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (ρ : Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : s.length ≤ T)
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)
include ρ q cap len sizes primes divides base sq

theorem complete (F : Cell s → Z) :
    Panel.Signal H F g e₀ p d η ζ ∨ Compact F T n d := by
  by_cases h : Panel.Signal H F g e₀ p d η ζ
  · exact Or.inl h
  have win := (q.costs ρ.room.panel).window
  have b := reserve ((by decide : 1 ≤ 2).trans win.types) len
    (card_image_le.trans cap : (H.image g).card ≤ _)
  obtain ⟨A,v,y⟩ := recurse ρ.room q base sq len b (start H g p sizes primes divides h)
  refine Or.inr ⟨A,v,y,Formula.correct v,(Formula.expanded y).trans (nodes len),?_,
    fun _ e m => Formula.check_exact v e m⟩
  exact (Formula.bounded y).trans ((count win base len).trans
    (Nat.pow_le_pow_right (by decide) (ρ.space T q.ceiling)))

end QIso.Restriction

