import Quasigroup.SharedShape

/-! The same code determines the image of a polar form over a product of different primes. Entries are read in the prime field of the output slot. -/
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
variable {e e' : Move s t}
open Cluster

open Assembly Fourier

theorem polar (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (h : Same G F e₀ k e e') (L : Form (Cell s))
    (v : Narrow (rel G F) k (fun d => castForm d.act L)) :
    castForm e.act L = castForm e'.act L := by
  apply Assembly.ext (Panel.target e₀) p
  intro i j
  have eq (m : Move s t) := cast_entry (Panel.product s) p (Panel.target e₀) m.act
    (Panel.components e₀ m) (Panel.aligns e₀ m) i j L
  rw [eq,eq]
  refine (h j i).2 (p i) Fact.out (entry (Panel.product s) p i j L) ?_
  have z := v.map (entry (Panel.target e₀) p i j)
  simp_rw [eq] at z
  exact z

end QIso.Shared

