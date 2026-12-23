import Quasigroup.CatalogPair

/-! Use the tentative blocks only for comparisons. Reconstruct a full answer by searching its original short list, with the correct tag. Off that list a fixed default suffices. -/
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
abbrev Grid (s t : Shape.{a}) := Focus s → Focus s → Test s t

def checkAll (L : Request s) (q : Grid s t) (M : Request t) :=
  kind L = kind M ∧ ∀ i j, q i j L M

def assignment (q : Grid s t) (L : Request s) : Request t :=
  (pick (P.offer y L) (checkAll L q)).getD (.inl 0)

def assignments (r d : ℕ) : Trials.{a+1} (Request s → Request t) :=
  (Trials.all (fun i => Trials.all (fun j => test e₀ p P y i j r d))).change
    (assignment P y)

omit [∀ i, Module (ZMod (p i)) i.axis.V]

theorem full_test {e : Move s t} {q : Grid s t}
    (u : ∀ i j, Checks e₀ p P i j e (q i j)) {L : Request s} (m : L ∈ P.asks)
    (M : Request t) : checkAll L q M ↔ answer e L = M := by
  rw [← identical_at e₀ p,checkAll]
  have h : kind (answer e L) = kind L := kind_move _ _
  rw [h]
  exact and_congr_right (fun _ => forall_congr' fun i => forall_congr' fun j => u i j _ m M)

theorem assignment_ok (v : Good (rel G F) answer k P) {e : Move s t}
    (m : rel G F y e) {q : Grid s t} (u : ∀ i j, Checks e₀ p P i j e (q i j)) :
    Agrees P (assignment P y q) (answer e) := by
  intro L l
  have r := full_test e₀ p P u l
  rw [assignment,found ((v y L l).2 e m) ((r _).mpr rfl) (fun a _ t => ((r a).mp t).symm)]
  rfl

end QIso.Catalog

