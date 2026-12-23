import Quasigroup.PrimeCutsBound
import Quasigroup.PrimeCutsSites
import Quasigroup.IsolationAssembly

/-! Flatten the factors only after recovering their fields and prime labels. The spaces and the covering groups live in the input universe. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

abbrev row (i : I) := (B i).A.I
abbrev component (i : I) (j : row D B i) := (B i).Y j
abbrev rows := Sigma (row D B)

abbrev board (i : I) : Projection G (∀ j, component D B i j) := projections D B i

abbrev map := Isolation.flat (J := row D B) (C := component D B) (board D B)

theorem flat_order : Fintype.card (rows D B) = ∑ i, Fintype.card (B i).A.I :=
  Fintype.card_sigma

omit [Fintype I] in
theorem flat_gap [Finite G] :
    Gap (kernel D) ((map D B).ker.map (joint (board D B)).subtype) := by
  rw [map,Isolation.flat_kernel]
  exact enclosure D B

omit [Fintype I] in
theorem flat_exact (k : (combined (projections D B)).ker.map (joint (projections D B)).subtype =
    kernel D) :
    (map D B).ker.map (joint (board D B)).subtype = kernel D := by
  rw [map,Isolation.flat_kernel]
  exact k

def primes := insert 2 (Finset.univ.image fun i => (D i).p)

abbrev Choices (q b : ℕ) :=
  ∀ k : rows D B, Lift (component D B k.1 k.2) (D k.1).p q b

omit [Fintype I] in
theorem covers (law : Multipliers.{u}) (r : 43 ≤ l)
    (w : q^8 < 2^((l-14)/2)) (ratio : q*10 ≤ ((l-10)/8)^2*b) :
    Nonempty (Choices D B q b) := by
  refine ⟨fun k => ?_⟩
  exact (lift law r w ratio ((B k.1).U k.2).A ((B k.1).A.rank k.2)).some

abbrev splitMap (Z : Choices D B q b) :
    ∀ k : rows D B, (Z k).L →* component D B k.1 k.2 :=
  fun k => (Z k).z

end QIso.PrimeCuts

