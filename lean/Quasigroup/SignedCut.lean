import Quasigroup.SignedPreserve

/-! When the remaining group is generated on the complement, fixation
of the reserved rows and the two linear charts follow automatically. -/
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

theorem out_of_range {g : G} (h : Located s U C g) (clear : Outside P C)
    (d : Side) (r : Fin 6) (x : K) : g • atom d (P r) x = atom d (P r) x := by
  obtain ⟨e,f,i,j,y,_,hi,hj,a⟩ := h
  change acts (V I K) g _ = _
  rw [a,push_atom,row_away _ _ (clear i hi r),row_away _ _ (clear j hj r),
    mul_zero,mul_zero,map_zero,map_zero,add_zero,add_zero]

theorem cut_fixed {g : H} (h : g ∈ piece s U C H) (clear : Outside P C)
    (d : Side) (r : Fin 6) (x : K) : g.val • atom d (P r) x = atom d (P r) x := by
  have m : piece s U C H ≤ MulAction.stabilizer H (atom d (P r) x) :=
    (Subgroup.closure_le _).mpr (fun _ a => out_of_range a clear d r x)
  exact m h

def linearCut (levi : Levi s I G)
    (iso : ∀ g : H, ∀ z v : V I K, s.form (g.val • z) (g.val • v) = s.form z v)
    (clear : Outside P C) (ch : Chart ρ K (whole C pos))
    (gen : ∀ g : H, g ∈ piece s (halves C) C H) :
    Access P s ρ (halves C) :=
  withLinear levi (fun g => ⟨iso g,cut_fixed (gen g) clear⟩) clear
    (fun d => ch.part d (fun g => preserves_piece (gen g) _))

def formCut (B : Frame (I := I) s G) (low : Lower s I G)
    (clear : Outside P C) (ch : Chart ρ K (whole C pos))
    (gen : ∀ g : H, g ∈ piece s (whole C) C H) :
    Access P s ρ (whole C) :=
  withForm B low (fun g => cut_fixed (gen g) clear) clear ch


end QIso.Signed
