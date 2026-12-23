import Quasigroup.SharedCount

/-! A single record of basis images determines the fully expanded formula at a fixed target, simultaneously on all branches and at all depths. -/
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
    Panel.Signal H F g e₀ p d η ζ ∨ Fits H F g T n d := by
  by_cases h : Panel.Signal H F g e₀ p d η ζ
  · exact Or.inl h
  have cfg := q.costs ρ.room.panel
  have win := cfg.window
  have a : (H.image g).card ≤ 2^(prefixBits T/2) := card_image_le.trans cap
  have b := reserve ((by decide : 1 ≤ 2).trans win.types) len a
  have u := start H g p size primes divides h
  obtain ⟨A,v,y,c⟩ := recurse ρ.room q base sq len b u
  have f := simultaneous cfg.fits (current b) len q.width u c
  refine Or.inr ⟨A,v,y,Formula.correct v,(Formula.expanded y).trans (nodes len),?_,
    Formula.check_exact v,?_,?_⟩
  · exact (Formula.bounded y).trans ((Restriction.count win base len).trans
      (Nat.pow_le_pow_right (by decide) (ρ.space T q.ceiling)))
  · intro j m
    obtain ⟨S,l,t⟩ := f (g j)
    exact Few.actual ⟨S,l,fun e z => t e ⟨mem_image.mpr ⟨j,m,rfl⟩,z⟩⟩
  have i : (H.image g).card * 2^cost T ≤ 2^prefixBits T := by
    apply (Nat.mul_le_mul_right _ a).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have y := (sizes win.types len).2.2
    omega
  obtain ⟨S,l,t⟩ := (total (H.image g) f).weaken i
  apply Few.actual
  refine ⟨S,l,?_⟩
  rintro e ⟨j,m,z⟩
  have w : g j ∈ H.image g := mem_image.mpr ⟨j,m,rfl⟩
  exact t e ⟨g j,w,w,z⟩

end QIso.Shared

