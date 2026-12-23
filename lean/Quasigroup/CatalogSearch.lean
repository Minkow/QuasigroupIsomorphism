import Quasigroup.CatalogAssignment

/-! The finite enumeration itself, before deleting duplicate or unsuccessful outcomes, costs at most the number of short basis records. -/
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

theorem search :
    Runs (rel G F y) ((k*r+k*r)*s.length*s.length) (assignments e₀ p P y r d)
      (fun e z => Agrees P z (answer e)) := by
  have u := run_all fun i => run_all fun j =>
    pair_test e₀ p P y i j h cap small primes inputs quiet v
  rw [Panel.width] at u
  exact u.change (assignment P y) (fun _ m _ z => assignment_ok e₀ p P y v m z)

end QIso.Catalog

