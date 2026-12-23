import Quasigroup.SignedSingleLeaf

/-! The two marked subgroups may be joined before constructing the
flag. The other factor must be trivial on the given coordinate space. -/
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
variable {F : Component s I H} {form : Bool} {n cost idx : ℕ}
  {F' : Component s' I' H} {form' : Bool} {C' : Set I'} {i' j' : I'}

def Idle (F : Component s I H) (Y : Type*) [AddCommGroup Y] [DistribMulAction G Y] :=
  ∀ g ∈ F.D, acts Y g.val = 1

theorem idle_anchor (v : Idle F (V I' K')) (a : Reserve C' J' i' j') :
    ∀ g ∈ F.region form J ⊔ F'.region form' J', Anchored K' i' j' g := by
  intro g m d x
  have c (k : I') (t : k = i' ∨ k = j') :
      F.region form J ⊔ F'.region form' J' ≤
        MulAction.stabilizer H (atom d k x) := by
    apply sup_le
    · intro u hu
      exact DFunLike.congr_fun (v u (F.sub _ _ hu)) (atom d k x)
    intro u hu
    rcases t with rfl|rfl
    · exact (a.anchor u hu d x).1
    exact (a.anchor u hu d x).2
  exact ⟨c _ (.inl rfl) m,c _ (.inr rfl) m⟩

theorem joined_regions (v : Idle F (V I' K')) (w : Idle F' (V I K))
    (inc : J ⊆ C) (inc' : J' ⊆ C') :
    F.region form J ⊔ F'.region form' J' ≤
      generated H s (profile form C) J s' (profile form' C') J' := by
  apply sup_le
  · apply Subgroup.closure_mono
    intro g m
    obtain ⟨d,e,i,j,x,t,a,b,c⟩ := F.located inc m
    exact Or.inl ⟨⟨d,e,i,j,x,t,a,b,c⟩,v _ m.1⟩
  apply Subgroup.closure_mono
  intro g m
  obtain ⟨d,e,i,j,x,t,a,b,c⟩ := F'.located inc' m
  exact Or.inr ⟨w _ m.1,⟨d,e,i,j,x,t,a,b,c⟩⟩


end QIso.Signed
