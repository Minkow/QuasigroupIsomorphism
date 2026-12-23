import Quasigroup.SignedSilence
import Quasigroup.SignedAssemble
import Quasigroup.SignedSix

/-! Projection of a join onto either retained factor transfers its
fixed pairs and its half-space conditions. -/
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

omit [Module (ZMod p) K] [Module (ZMod p) K']

theorem Silent.state (w : Silent F' (V I K)) {g : G}
    (m : g ∈ F.region form C ⊔ F'.region form' C') :
    State s form C g := by
  have c : ∀ a ∈ F.region form C, ∀ b ∈ F'.region form' C', a*b = b*a :=
    fun _ l _ r => F.central (F.sub _ _ l) (w _ (F'.sub _ _ r))
  obtain ⟨⟨a,b⟩,q⟩ := combine_onto c ⟨g,m⟩
  change a.val*b.val = g at q
  have e (x : V I K) : g • x = a.val • x := by
    rw [←q,mul_smul,show b.val • x = x from DFunLike.congr_fun
      (w _ (F'.sub _ _ b.property)) x]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t d z
    rw [e,e,(F.regular a.property).half t d]
  · intro t z
    rw [e,(F.regular a.property).quad t]
  intro d i u x
  rw [e,F.inactive u a.property]

theorem joined_total (h : F.region form C ⊔ F'.region form' C' = H) :
    (F.descend H).region form C ⊔ (F'.descend H).region form' C' = ⊤ := by
  obtain ⟨l,r⟩ := sup_le_iff.mp h.le
  rw [Component.descended l,Component.descended r,←Subgroup.subgroupOf_sup _ _ _ l r,h,
    Subgroup.subgroupOf_self]

def HasRoots.join_access (h : HasRoots F form Set.univ) (w : Silent F' (V I K))
    (u : Outside P C) (incl : H ≤ F.region form C ⊔ F'.region form' C')
    (ch : Chart ρ K (whole C pos)) : Access P s ρ (profile form C) :=
  h.access u (fun g => (w.state (incl g.property)).out)
    (fun t g => (w.state (incl g.property)).regular.half t) ch

end QIso.Signed
