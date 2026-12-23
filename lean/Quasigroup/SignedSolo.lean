import Quasigroup.DetectionEither
import Quasigroup.SignedCut

/-! An independent lift on the other slot turns every signed reading
into an element of the one-slot group algebra. -/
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

variable {Y : Type i} [AddCommGroup Y] [DistribMulAction G Y]

def Independent (G X Y : Type*) [Group G] [AddCommGroup X] [AddCommGroup Y]
    [DistribMulAction G X] [DistribMulAction G Y] : Prop :=
  ∀ g : G, ∃ h : G, acts X h = acts X g ∧ acts Y h = 1

variable (ind : Independent G (V I K) Y)
include ind

omit [DecidableEq I] [Fintype I] in
theorem free_difference {u : A I K} (m : Realizes G u) :
    u - 1 ∈ solo G (V I K) Y := by
  obtain ⟨g,rfl⟩ := m
  obtain ⟨h,t,k⟩ := ind g
  rw [←t]
  exact (solo G (V I K) Y).sub_mem (solo_act k) (one_mem _)

theorem free_unit (h : Levi s I G) (d : Side) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    unit d i d k ∈ solo G (V I K) Y := by
  rw [←consecutive s d ij jk ik]
  exact (solo G (V I K) Y).mul_mem (free_difference ind (h d _ _ ij 1))
    (free_difference ind (h d _ _ jk 1))

omit ind in
theorem scan_by_move (s : Shape K) (d : Side) (i : I) (off : Away L j)
    (a : band K L) : unit d i d j * (push s d j a.val - 1) = scan s d i a := by
  apply AddMonoidHom.ext
  intro z
  change atom d i (row d j (push s d j a.val z - z)) = atom d i (signal s a.val z)
  rw [map_sub,target _ _ _ (off.zero d a),add_sub_cancel_left]

theorem free_scan (h : Levi s I G) (off : Clear P L) (m : Supports s G d (P 0) L)
    (out : ∀ r, i ≠ P r) (a : band K L) : scan s d i a ∈ solo G (V I K) Y := by
  refine Detection.extend (spans K L) (solo G (V I K) Y).toAddSubgroup (scan s d i) ?_ a
  intro b hb
  rw [←scan_by_move s d i (off 0) b]
  exact (solo G (V I K) Y).mul_mem
    (free_unit ind h d (out 1) (P.injective.ne (show (1:Fin 6) ≠ 0 by decide)) (out 0))
    (free_difference ind (m.on_basis hb))


end QIso.Signed
