import Quasigroup.CatalogBlocks
import Quasigroup.CatalogRecurse

/-! For each ordered pair of slots, turn the two candidate linear assignments into a test on a single question and one of its offered answers. -/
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

abbrev Test (s t : Shape.{a}) := Request s → Request t → Prop

def sameAt (L M : Request t) :=
  ordinary (Panel.target e₀) i j L = ordinary (Panel.target e₀) i j M ∧
    bilinear (Panel.target e₀) p i j L = bilinear (Panel.target e₀) p i j M

def Checks (e : Move s t) (q : Test s t) :=
  ∀ L ∈ P.asks, ∀ M, q L M ↔ sameAt e₀ p i j (answer e L) M

def test (r d : ℕ) : Trials.{a} (Test s t) :=
  let x := ordinary (Panel.product s) i j
  let z := ordinary (Panel.target e₀) i j
  let u := bilinear (Panel.product s) p i j
  let v := bilinear (Panel.target e₀) p i j
  let left := guesses (projectList P x z) y (p i) r d
  let right := guesses (projectList P u v) y (p i) r d
  (left.zip right).change fun w L M => w.1 (x L) = z M ∧ w.2 (u L) = v M

omit [∀ i, Module (ZMod (p i)) i.axis.V] in
theorem identical_at {L M : Request t} :
    (kind L = kind M ∧ ∀ i j, sameAt e₀ p i j L M) ↔ L = M := by
  refine ⟨fun ⟨c,w⟩ => separated (Panel.target e₀) p c
    (fun i j => (w i j).1) (fun i j => (w i j).2),?_⟩
  rintro rfl
  exact ⟨rfl,fun _ _ => ⟨rfl,rfl⟩⟩

end QIso.Catalog

