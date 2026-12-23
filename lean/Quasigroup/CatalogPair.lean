import Quasigroup.CatalogTest

/-! The same no-exit condition rules out long bases for ordinary blocks and for polar blocks expressed over the actual prime field of the output slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Palette Numbering.Paper
open Shared (rel allowance)
variable (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (P : Sheet Z s t) (y : Cell t → Z) (i j : Focus s)
variable (h : Fits T d r η) (cap : G.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T)
    (primes : ∀ i, p i ≤ 2^T)
    (inputs : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d)
    (quiet : ¬ Panel.Signal G F id e₀ p d η ζ)
    (v : Good (rel G F) answer k P)
include h cap small primes inputs quiet v

theorem pair_test :
    Runs (rel G F y) (k*r+k*r) (test e₀ p P y i j r d) (Checks e₀ p P i j) := by
  let a := fun e : Move s t => Panel.components e₀ e j
  let b := fun e : Move s t => Panel.components e₀ e i
  let c := fun e : Move s t => Assembly.out p (Panel.components e₀ e) i
  have z : Fintype.card (j.send e₀).axis.V ≤ 2^d :=
    (Fintype.card_congr (j.linear e₀).toEquiv).symm.le.trans (inputs j)
  have w : ¬ Thinning.Images (p i) d η (Shared.action (rel G F) G b) := by
    intro x
    unfold Shared.action at x
    rw [Shared.rel_active] at x
    exact quiet ⟨i,Or.inl (Or.inl x)⟩
  have u : ¬ Thinning.Images (p i) d η (Shared.action (rel G F) G c) := by
    intro x
    unfold Shared.action at x
    rw [Shared.rel_active] at x
    apply quiet
    refine ⟨i,Or.inl (Or.inr (Thinning.restrict x ?_))⟩
    rintro _ ⟨_,⟨e,m,rfl⟩,rfl⟩
    exact ⟨e,m,rfl⟩
  have left := local_block a b y G h cap small (primes i) z w P
    (ordinary (Panel.product s) i j) (ordinary (Panel.target e₀) i j) v
    (fun e => ordinary_move _ _ e.act (Panel.components e₀ e) (Panel.aligns e₀ e) i j)
  have right := local_block a c y G h cap small (primes i) z u P
    (bilinear (Panel.product s) p i j) (bilinear (Panel.target e₀) p i j) v
    (fun e => bilinear_move _ _ p e.act (Panel.components e₀ e) (Panel.aligns e₀ e) i j)
  unfold test
  apply (left.zip right).change
  rintro e _ ⟨x,z⟩ ⟨l,o⟩ L m M
  unfold sameAt
  dsimp only at l o ⊢
  rw [l L m,o L m]

end QIso.Catalog

