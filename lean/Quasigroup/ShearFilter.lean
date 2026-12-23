import Quasigroup.ScalarCocycle
import Quasigroup.FilterTransfer

/-! Filter a cocycle on an additive root subgroup normalized by two
block elements. The parameters may have a kernel in the ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

open BlockTest
variable {X : Type w} [AddCommGroup X] {a b : Shape} {A B : AddMonoid.End X}
    {s t : G} {σ : Multiplicative X →* G}

def linear (V : Type*) [AddCommGroup V] [DistribMulAction G V] (g : G) :
    AddMonoid.End V := DistribMulAction.toAddMonoidHom V g

theorem shear_action (h : P.error s = 0)
    (e : ∀ x : X, σ (.ofAdd (A x))*s = s*σ (.ofAdd x)) (x : X) :
    P.error (σ (.ofAdd (A x))) = linear V s (P.error (σ (.ofAdd x))) := by
  have k := congrArg P.error (e x)
  rw [P.cocycle,P.cocycle,h,smul_zero,add_zero,zero_add] at k
  exact k

variable [vec : Module (ZMod p) V] [Finite V] [src : Module (ZMod p) X]

include src in
theorem parameters : IsPGroup p (Multiplicative X) := by
  intro x
  refine ⟨1,?_⟩
  rw [pow_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow,←Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_self,zero_smul]
  rfl

include vec src
theorem shear_filter (hs : P.error s = 0) (ht : P.error t = 0)
    (i : ∀ x, σ (.ofAdd (A x))*s = s*σ (.ofAdd x))
    (j : ∀ x, σ (.ofAdd (B x))*t = t*σ (.ofAdd x))
    (left : a.forward A = 0) (right : b.forward B = 0)
    (W : AddSubgroup V) (stable : ∀ x : X, ∀ v ∈ W, σ (.ofAdd x) • v ∈ W)
    (into : ∀ v : V, a.keep (linear V s) (b.keep (linear V t) v) ∈ W)
    (x : X) : P.error (σ (.ofAdd x)) ∈ W := by
  letI := DistribMulAction.compHom V σ
  let R := fromFunction (fun g => P.error (σ g)) (fun g h => by
    dsimp only
    rw [map_mul,P.cocycle]
    rfl)
  have val (g : Multiplicative X) : R.error g = P.error (σ g) := fromFunction_value _ _ g
  rw [← val]
  apply R.supported (parameters (p := p)) (fun g => stable g.toAdd)
  intro f kill law g
  let D := fun u : X => P.error (σ (.ofAdd u))
  have h : ∀ u v, f (D (u+v)) = f (D u) + f (D v) := by
    intro u v
    have k := law (.ofAdd u) (.ofAdd v)
    simp only [val] at k
    exact k
  have eq := two_filters (D := D) (P.shear_action hs i) (P.shear_action ht j) left right h g.toAdd
  rw [val]
  exact eq.symm.trans (kill (into _))

end QIso.Gluing.Patch
