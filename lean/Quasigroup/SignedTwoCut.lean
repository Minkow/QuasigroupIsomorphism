import Quasigroup.SignedJoinedCut
import Quasigroup.SignedTwoChoices

/-! Two independent factors may have different fields, ranks, and form
types. Independence is derived on the original tensor before restriction. -/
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

variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'} {U' : Side → Set (Side × I')}
  {P' : Fin 6 ↪ I'} {J' B' : Set I'}

variable [Module (ZMod p) K']
  {X : Type i} [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
  {Y : Type m} [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y]

open Gluing Moving Module
variable {F : Component s I G} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'} {i' j' : I'}

variable [Finite G] [Finite K] [Finite K'] [Finite M]

def HasRoots.two_cut (h : HasRoots F form Set.univ) (h' : HasRoots F' form' Set.univ)
    (P : Fin 6 ↪ I) (P' : Fin 6 ↪ I')
    (room : 9 ≤ Fintype.card I) (room' : 9 ≤ Fintype.card I')
    (v : Silent F (V I' K')) (w : Silent F' (V I K))
    (full : F.D ⊔ F'.D = ⊤)
    (retained : F.region form (remaining P) ⊔ F'.region form' (remaining P') = H)
    (ch : Chart ρ K (whole (remaining P) pos))
    (ch' : Chart ρ K' (whole (remaining P') pos))
    (R₀ : Section G (X ⊗[ZMod p] Y) M) (q : Onto G (V I K) X)
    (r : Onto G (V I' K') Y)
    (cap : Nat.card (V I K)^2 ≤ cost) (cap' : Nat.card (V I' K')^2 ≤ cost)
    (unit : p ≤ cost) (budget : Nat.card (V I K)^6 * Nat.card (V I' K')^6 ≤ idx)
    (dim : finrank (ZMod p) M ≤ n) : Tail (blind_stable ρ M) n cost idx := by
  obtain ⟨l,u⟩ := sup_le_iff.mp retained.le
  let T := h.join_access w (apart P) retained.ge ch
  let T' := h'.join_access v (apart P') (retained.ge.trans (sup_comm _ _).le) ch'
  have e := (h.restrict (Set.subset_univ _)).descend l
  have e' := (h'.restrict (Set.subset_univ _)).descend u
  exact two_flags T T' R₀ q r e e' (v.independent w full)
    (w.independent v ((sup_comm _ _).trans full)) (v.idle H) (w.idle H)
    (space P room) (space P' room') (joined_total retained) cap cap' unit budget dim

end QIso.Signed
