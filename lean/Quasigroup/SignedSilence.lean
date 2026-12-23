import Quasigroup.SignedDescent
import Quasigroup.SignedJoinIndex
import Quasigroup.SignedTogether

/-! Elements invisible in one space centralize its faithful normal
component. This gives actual lifts into either factor of the ambient group. -/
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

def Silent (F : Component s I G) (Y : Type*) [AddCommGroup Y] [DistribMulAction G Y] :=
  ∀ g ∈ F.D, acts Y g = 1

omit [Module (ZMod p) K] [Module (ZMod p) K'] [DecidableEq I] [DecidableEq I']
omit [Fintype I'] in
theorem Silent.idle (v : Silent F (V I' K')) (H : Subgroup G) :
    Idle (F.descend H) (V I' K') := fun g m => v g.val m

theorem Component.central (F : Component s I G) {a b : G} (m : a ∈ F.D)
    (n : acts (V I K) b = 1) : a*b = b*a := by
  have z : a = b*a*b⁻¹ := by
    apply F.same m (F.normal.conj_mem _ m _)
    rw [map_mul,map_mul,n,one_mul]
    have y : acts (V I K) b⁻¹ = 1 := by
      have e := map_mul (acts (V I K)) b b⁻¹
      rwa [mul_inv_cancel,map_one,n,one_mul,eq_comm] at e
    rw [y,mul_one]
  exact eq_mul_inv_iff_mul_eq.mp z

theorem Silent.commute (w : Silent F' (V I K)) :
    ∀ a ∈ F.D, ∀ b ∈ F'.D, a*b = b*a :=
  fun _ m _ n => F.central m (w _ n)

theorem Silent.independent (v : Silent F (V I' K')) (w : Silent F' (V I K))
    (full : F.D ⊔ F'.D = ⊤) : Independent G (V I K) (V I' K') := by
  intro g
  have hg : g ∈ F.D ⊔ F'.D := full.symm ▸ (Subgroup.mem_top g)
  obtain ⟨⟨a,b⟩,q⟩ := combine_onto (w.commute (F := F)) ⟨g,hg⟩
  change a.val*b.val = g at q
  exact ⟨a.val,by rw [←q,map_mul,w _ b.property,mul_one],v _ a.property⟩

end QIso.Signed
