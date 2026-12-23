import Quasigroup.PanelRange

/-! The product modulus is supplied only as a square-free common multiple of the slot primes. Both annihilation identities follow, including for the empty product. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
variable {n : ℕ}
open Numbering.Paper Filter

theorem kills (divides : ∀ i, p i ∣ n) (x : Cell s) : n • x = 0 := by
  apply (product s).injective
  rw [map_nsmul,map_zero]
  funext i
  obtain ⟨k,u⟩ := divides i
  change n • (product s x i) = 0
  rw [u,mul_smul,← Nat.cast_smul_eq_nsmul (ZMod (p i)),
    ZMod.natCast_self,zero_smul]

include e₀ in
omit [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V] in
theorem both (divides : ∀ i, p i ∣ n) (y : Cell t) : n • y = 0 := by
  obtain ⟨x,rfl⟩ := e₀.act.surjective y
  rw [← map_nsmul,kills p divides,map_zero]

theorem source (small : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d)
    (e₀ : Move s t) : Small t d := by
  intro B b
  have m : ∃ i : Focus s, (i.send e₀).axis = B := by
    clear small
    induction e₀ with
    | nil => cases b
    | @cons C D s t c e ih =>
      rcases List.mem_cons.mp b with rfl|w
      · exact ⟨.here,rfl⟩
      obtain ⟨i,y⟩ := ih w
      exact ⟨.next i,y⟩
  obtain ⟨i,rfl⟩ := m
  rw [← Fintype.card_congr (i.linear e₀).toEquiv]
  exact small i

variable (ρ : Room d) (q : Range W T d η ζ)
include ρ q

theorem table (cap : H.card ≤ 2^prefixBits T) (len : s.length ≤ T)
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (modulus : n ≤ 2^T) (sq : Squarefree n) :
    Signal H f g e₀ p d η ζ ∨ Accurate f n d := by
  letI := NeZero.mk sq.ne_zero
  letI : Module (ZMod n) (Cell s) := AddCommGroup.zmodModule (kills p divides)
  letI : Module (ZMod n) (Cell t) := AddCommGroup.zmodModule (both e₀ p divides)
  exact uniform H f g e₀ p ρ q cap len (source (fun i => (sizes i).2) e₀) primes
    (fun i => (sizes i).1) modulus sq

end QIso.Panel

