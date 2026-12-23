import Quasigroup.CatalogScreen

/-! The list is computed from a single reader, the primes, and one target table. Its definition has no transporter input. The proof counts assignments before applying the decoder. -/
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
    (R : Reader Z s t (Formula Z t)) (A : Formula Z s)

def attempts (r d : ℕ) (y : Cell t → Z) := assignments e₀ p R.pool y r d

def answers (r d : ℕ) (y : Cell t → Z) :=
  screen A y (run R y (attempts e₀ p R r d y))

theorem answers_length (y : Cell t → Z) :
    (answers e₀ p R A r d y).length ≤ (attempts e₀ p R r d y).count :=
  (List.length_filter_le _ _).trans run_count

theorem answers_pass (y : Cell t → Z) (B : Formula Z t) (m : B ∈ answers e₀ p R A r d y) :
    Pass A y B := (screened.mp m).2

def Covers (G : Finset (Cell t → Z)) (F : Cell s → Z) (r d T : ℕ) :=
  ∀ y ∈ G, (attempts e₀ p R r d y).count ≤ 2^Shared.cost T ∧
    ∀ e : Move s t, A.push e ∈ answers e₀ p R A r d y ↔ ∀ x, y (e.act x) = F x

theorem covers (h : Fits T d r η) (cap : G.card ≤ 2^prefixBits T)
    (len : s.length ≤ T) (primes : ∀ i, p i ≤ 2^T)
    (inputs : ∀ i : Focus s, Fintype.card i.axis.V ≤ 2^d)
    (quiet : ¬ Panel.Signal G F id e₀ p d η ζ) (a : A.Valid F)
    (v : Sound (rel G F) answer (allowance T s.length) R A.push) :
    Covers e₀ p R A G F r d T := by
  intro y m
  have u := search e₀ p _ y h cap (Shared.sizes h.types len).1 primes inputs quiet v.1
  refine ⟨(u.weaken (Shared.charge h.types len h.few)).1,fun e => ?_⟩
  exact Catalog.exact a e (fun c => run_ok v u ⟨m,c⟩)

end QIso.Catalog

