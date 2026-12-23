import Quasigroup.SignedDouble

/-! Detection for entire subgroups generated on disjoint index sets
and the consequent short flag for any invariant section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

open Congruence
variable {P : Fin 6 ↪ I} {L N : Set (Side × I)}
  {R : Section G (V I K ⊗[ZMod p] V I K) M}
  {H : Subgroup G}
  {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
  {ρ : H →* (Module.End (ZMod p) W)ˣ}

variable {U : Side → Set (Side × I)}

variable {J B C : Set I}

def cells (s : Shape K) (U : Side → Set (Side × I)) (J : Set I) (H : Subgroup G) : Set H := {g | Located s U J g.val}

def piece (s : Shape K) (U : Side → Set (Side × I)) (J : Set I) (H : Subgroup G) := Subgroup.closure (cells s U J H)

namespace Access
variable (T : Access P s ρ U) (R : Section G (V I K ⊗[ZMod p] V I K) M)
include T R

theorem on_blocks (sep : Disjoint J B) {g f : H}
    (left : g ∈ piece s U J H) (right : f ∈ piece s U B H) :
    Silent (blind ρ M) g f := by
  refine Silent.both_sets (blind_stable ρ M) ?_ left right
  intro x a y b
  have h := T.separate R sep (g := x.val) (f := y.val) a b
  exact h.2.silence h.1

open Gluing Module

def flag [Finite G] [Finite M] {n cost k : ℕ} (L : Blocks H p cost k)
    (bound : finrank (ZMod p) M ≤ n) (sep : Disjoint J B)
    (big : L.H ≤ piece s U J H) (small : ∀ i, L.a i ∈ piece s U B H) :
    Tail (blind_stable ρ M) n cost k := by
  let D : Blocks H p cost k := { L with
    left := piece s U J H
    right := piece s U B H
    generate := by rw [Subgroup.closure_eq]; exact big
    express := by intro i; rw [Subgroup.closure_eq]; exact small i }
  exact D.short (blind_stable ρ M) bound (fun _ a _ b => T.on_blocks (R := R) sep a b)

end Access

end QIso.Signed
