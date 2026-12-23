import Quasigroup.SignedAccess

/-! Two signed root differences with disjoint supports vanish on the
blind submodule. Diagonal roots are allowed when present in the group. -/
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

def Located (s : Shape K) (U : Side → Set (Side × I)) (J : Set I) (g : G) :=
  ∃ d e i j x, Edge U d i e j ∧ i ∈ J ∧ j ∈ J ∧
    acts (V I K) g = push s d i (atom e j x)

omit [Module (ZMod p) K] in
theorem pair_eq {g : G} (h : acts (V I K) g = push s d i (atom e j x)) :
    win (V I K) (V I K) g = (diff s d i e j x,diff s d i e j x) := by
  change (acts (V I K) g - 1,acts (V I K) g - 1) = _
  rw [h]
  rfl

namespace Access
variable (T : Access P s ρ U) (R : Section G (V I K ⊗[ZMod p] V I K) M)
include T

theorem separate {J B : Set I} (sep : Disjoint J B) {g f : G}
    (left : Located s U J g) (right : Located s U B f) :
    win (V I K) (V I K) g * win (V I K) (V I K) f = 0 ∧
    Captured R (blind ρ M) (win (V I K) (V I K) g) (win (V I K) (V I K) f) := by
  obtain ⟨d,e,i,j,x,u,hi,hj,hg⟩ := left
  obtain ⟨k,l,a,b,y,v,ha,hb,hf⟩ := right
  rw [pair_eq hg,pair_eq hf]
  have away {r t : I} (m : r ∈ J) (n : t ∈ B) : r ≠ t := fun h =>
    Set.disjoint_left.mp sep m (h.symm ▸ n)
  have z := disjoint s d e k l (away hi ha) (away hi hb) (away hj ha) (away hj hb) x y
  exact ⟨Prod.ext z z,T.roots R u v (away hi ha) (away hi hb) (away hj ha) (away hj hb) x y⟩

end Access

end QIso.Signed
