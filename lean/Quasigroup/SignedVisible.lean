import Quasigroup.SignedSolo

/-! The root readings in either signature are ordinary probe entries
on the common carrier. The other slot and its coefficient field are arbitrary. -/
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

namespace Access
variable (T : Access P s ρ U) (ind : Independent G (V I K) Y)
include T ind
omit [Module (ZMod p) K]

def readAt (T : Access P s ρ U) (d : Side) (i : I) : W →+ A I K :=
  (scan s d i).comp (T.chart d).proj

theorem free (d : Side) (out : ∀ r, i ≠ P r) : IsReading ρ Y (T.readAt d i) := by
  refine ⟨fun x => free_scan ind T.levi (T.clear d) (T.available d 0) out
    ((T.chart d).proj x),?_⟩
  intro g x
  apply AddMonoidHom.ext
  intro z
  change atom d i (signal s ((T.chart d).proj ((ρ g).val x)).val (acts (V I K) g.val z)) =
    atom d i (signal s ((T.chart d).proj x).val z)
  rw [(T.chart d).law]
  exact congrArg (atom d i) ((T.fixed g).invariant _ z)

theorem visible_bit (u : Edge U d i e j) (x : K) : Seen ρ Y (bit s d i e j x) := by
  have vis := T.free ind d (i := i) (fun r => T.clear e r _ _ u.2)
  obtain ⟨a,h⟩ := (T.chart d).onto (axis u.1 x)
  have t : T.readAt d i a = bit s d i e j x := by
    rw [readAt,AddMonoidHom.comp_apply,h,scan_axis]
  rw [←t]
  exact .entry vis a

theorem visible_root (u : Edge U d i e j) (x : K) : Seen ρ Y (diff s d i e j x) := by
  rw [diff_split]
  exact .sum (T.visible_bit ind u _) (T.visible_bit ind u.symm _)

theorem visible {g : G} (h : Located s U J g) :
    Seen ρ Y (acts (V I K) g - 1) := by
  obtain ⟨d,e,i,j,x,m,_,_,t⟩ := h
  rw [t]
  exact T.visible_root ind m x

theorem left {g : G} (h : Located s U J g) (idle : acts Y g = 1) :
    SidePair ρ (win (V I K) Y g) := by
  change SidePair ρ (acts (V I K) g - 1,acts Y g - 1)
  rw [idle,sub_self]
  exact .left (T.visible ind h)

theorem right {g : G} (h : Located s U J g) (idle : acts Y g = 1) :
    SidePair ρ (win Y (V I K) g) := by
  change SidePair ρ (acts Y g - 1,acts (V I K) g - 1)
  rw [idle,sub_self]
  exact .right (T.visible ind h)

end Access

end QIso.Signed
