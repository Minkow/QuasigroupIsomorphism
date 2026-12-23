import Quasigroup.SignedRoot
import Quasigroup.SignedOutput

/-! The hypotheses for detection are local to the signed coordinates.
Any two noninteracting rank-one readings are then detected on every section. -/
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

structure Access (P : Fin 6 ↪ I) (s : Shape K) (ρ : H →* (Module.End (ZMod p) W)ˣ)
    (U : Side → Set (Side × I)) where
  levi : Levi s I G
  fixed : ∀ g : H, Steady P s (acts (V I K) g.val)
  clear : ∀ d, Clear P (U d)
  available : ∀ d r, Supports s G d (P r) (U d)
  chart : ∀ d, Chart ρ K (U d)

def Edge (U : Side → Set (Side × I)) (d : Side) (i : I) (e : Side) (j : I) :=
  (e,j) ∈ U d ∧ (d,i) ∈ U e

omit [Fintype I] [DecidableEq I] in
theorem Edge.symm (m : Edge U d i e j) : Edge U e j d i := ⟨m.2,m.1⟩

namespace Access
variable (T : Access P s ρ U) (R : Section G (V I K ⊗[ZMod p] V I K) M)
include T

omit T in
theorem scan_axis (s : Shape K) (d : Side) (i : I) {L : Set (Side × I)}
    (m : (e,j) ∈ L) (x : K) : scan s d i (axis m x) = bit s d i e j x := rfl

theorem bits {g : Side} (u : Edge U d i e j) (v : Edge U f a g b) (ia : i ≠ a)
    (jb : j ≠ b) (x y : K) :
    Captured R (blind ρ M) (bit s d i e j x,bit s d i e j x)
      (bit s f a g b y,bit s f a g b y) := by
  have r := probes R T.levi T.fixed (T.clear d) (T.clear f) (T.available d 0)
    (T.available f 3) (T.chart d) (T.chart f) (a := axis u.1 x) (b := axis v.1 y)
    (remote s e g jb x y)
  have v₀ := transfer (P := P) (x := axis u.1 x) (y := axis v.1 y) (d := d) (e := f)
    (R := R) (D := blind ρ M) T.levi ia (fun t => T.clear e t _ _ u.2) (fun t => T.clear g t _ _ v.2) r
  rwa [scan_axis,scan_axis s f] at v₀

theorem roots {g : Side} (u : Edge U d i e j) (v : Edge U f a g b)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (x y : K) :
    Captured R (blind ρ M) (diff s d i e j x,diff s d i e j x)
      (diff s f a g b y,diff s f a g b y) := by
  have plus (x y : A I K) : (x+y,x+y) = (x,x)+(y,y) := rfl
  rw [diff_split,diff_split s f,plus,plus]
  let k := weight s d (x * sign s d)
  let l := weight s f (y * sign s f)
  apply Captured.add₁ <;> apply Captured.add₂
  · exact T.bits R u v ia jb x y
  · exact T.bits R u v.symm ib ja x l
  · exact T.bits R u.symm v ja ib k y
  exact T.bits R u.symm v.symm jb ia k l

end Access

end QIso.Signed
