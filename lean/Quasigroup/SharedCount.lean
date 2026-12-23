import Quasigroup.SharedRecurse
import Quasigroup.SharedPrice

/-! For each target, count distinct transported syntax trees. Equality of color tables by itself would give a vacuous count of one. -/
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

def Actual (R : Ω → Prop) (n : ℕ) (f : Ω → A) :=
  ∃ S : Finset A, S.card ≤ n ∧ ∀ x, x ∈ S ↔ ∃ e, R e ∧ f e = x

theorem Few.actual (v : Few R n f) : Actual R n f := by
  obtain ⟨S,b,y⟩ := v
  let P := fun x => ∃ e, R e ∧ f e = x
  refine ⟨S.filter P,(card_filter_le _ _).trans b,fun x => ?_⟩
  rw [mem_filter]
  exact and_iff_right_of_imp (by rintro ⟨e,z,rfl⟩; exact y e z)

theorem simultaneous (h : Numbering.Paper.Fits T d r η) (cap : G.card ≤ 2^prefixBits T)
    (len : s.length ≤ T) (prime : W ≤ T)
    (u : Restriction.Regular G F e₀ n W d η ζ)
    {A : Formula Z s} (v : Consistent G F e₀ T A) (y : Cell t → Z) :
    Few (rel G F y) (2^cost T) (fun e => A.push e) := by
  have a := table h cap (sizes h.types len).1 prime u y
  exact (a.weaken (charge h.types len h.few)).read (v y)

def Fits (H : Finset J) (F : Cell s → Z) (g : J → Cell t → Z) (T n d : ℕ) :=
  ∃ A : Formula Z s, A.Valid F ∧ A.Budget (fan T) (budget d+1) n ∧
    A.evaluate = F ∧ A.nodes ≤ 2^(17*T^6) ∧ A.cost ≤ 2^footprint d ∧
    (∀ e : Move s t, ∀ y : Cell t → Z, (A.push e).evaluate = y ↔ ∀ x, y (e.act x) = F x) ∧
    (∀ j ∈ H, Actual (GraphCover.same F g j) (2^cost T) (fun e => A.push e)) ∧
    Actual (Panel.allowed H F g) (2^prefixBits T) (fun e => A.push e)

end QIso.Shared

