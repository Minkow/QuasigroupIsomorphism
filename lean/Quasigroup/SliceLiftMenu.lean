import Quasigroup.SliceLiftSingle

/-! One list of tests for all prime-field sections and all primary exponents. Its indices are ordered triples of matching rows and single unmatched rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
abbrev Match (pn : ι → ℕ) (p : ℕ) := {i // pn i = p}
abbrev Rest (pn : ι → ℕ) (p : ℕ) := {i // p ≠ pn i}
abbrev Label (pn : ι → ℕ) (p : ℕ) :=
  (Fin 3 → Match pn p) ⊕ Rest pn p

abbrev index (v : Fin 3 → Match pn p) (j : Fin 3) := (v j).val

structure Menu (d : Atlas π z pn a b) (p : ℕ) [Fact p.Prime] where
  covered : ∀ v : Fin 3 → Match pn p, Same D large d (index v) p
  rest : ∀ i : Rest pn p, Probe (send π z i.val) p a

def menu (p : ℕ) [Fact p.Prime] : Menu D large d p where
  covered v := Classical.choice (same D large (index v) d (fun j => (v j).property))
  rest i := Classical.choice (single d i.val i.property)

namespace Menu
variable {D large d} (U : Menu D large d p)

def test : Label pn p → Fin 3 → G
  | .inl v => back π z ∘ (U.covered v).t
  | .inr i => diagonal (send π z i.val (U.rest i).x)

def tests := Set.range U.test

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem valid : ∀ t ∈ U.tests, Screen.{u,u} t p a := by
  rintro _ ⟨v,rfl⟩
  cases v with
  | inl i => exact (U.covered i).test
  | inr i => exact (U.rest i).valid

end Menu

end QIso.SliceLift

