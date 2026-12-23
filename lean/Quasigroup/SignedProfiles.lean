import Quasigroup.SignedBlocks
import Quasigroup.SignedOpposite

/-! The natural and contragredient slots use complementary sets of
parameters. The full form group uses one set for both signatures. -/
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

def whole (J : Set I) (_ : Side) : Set (Side × I) := {t | t.2 ∈ J}
def halves (J : Set I) (d : Side) : Set (Side × I) := {t | t.2 ∈ J ∧ t.1 = opp d}

omit [DecidableEq I] [Fintype I] in
theorem full_edge (d e : Side) (hi : i ∈ C) (hj : j ∈ C) :
    Edge (whole C) d i e j := ⟨hj,hi⟩

omit [DecidableEq I] [Fintype I] in
theorem half_edge (d : Side) (hi : i ∈ C) (hj : j ∈ C) :
    Edge (halves C) d i (opp d) j :=
  ⟨⟨hj,rfl⟩,⟨hi,(opp_opp d).symm⟩⟩

def Outside (P : Fin 6 ↪ I) (C : Set I) := ∀ i ∈ C, ∀ r, i ≠ P r

def withForm (B : Frame (I := I) s G) (low : Lower s I G)
    (fix : ∀ g : H, ∀ d r x, g.val • atom d (P r) x = atom d (P r) (x : K))
    (clear : Outside P C) (ch : Chart ρ K (whole C pos)) : Access P s ρ (whole C) where
  levi := has_levi B
  fixed g := ⟨B.isometry g.val,fix g⟩
  clear _ r _ i m := clear i m r
  available d r := full_support B low d (fun _ i m => clear i m r)
  chart _ := ch

def withLinear (levi : Levi s I G)
    (fix : ∀ g : H, Steady P s (acts (V I K) g.val))
    (clear : Outside P C) (ch : ∀ d, Chart ρ K (halves C d)) :
    Access P s ρ (halves C) where
  levi := levi
  fixed := fix
  clear _ r _ i m := clear i m.1 r
  available d r := levi.half d (fun _ i m => clear i m.1 r) (fun _ _ m => m.2)
  chart := ch

theorem linear_cell {g : G} (hi : i ∈ J) (hj : j ∈ J) (inc : J ⊆ C)
    (eq : acts (V I K) g = step s d i j x) : Located s (halves C) J g :=
  ⟨d,opp d,i,j,_,half_edge d (inc hi) (inc hj),hi,hj,eq⟩

theorem full_cell {g : G} (hi : i ∈ J) (hj : j ∈ J) (inc : J ⊆ C)
    (eq : acts (V I K) g = push s d i (atom e j x)) : Located s (whole C) J g :=
  ⟨d,e,i,j,x,full_edge d e (inc hi) (inc hj),hi,hj,eq⟩


end QIso.Signed
