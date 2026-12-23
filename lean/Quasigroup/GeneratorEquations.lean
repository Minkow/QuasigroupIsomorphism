import Quasigroup.AffineSplit
import Quasigroup.ShortAnswer

/-! Equivariant linear tests and their potentials can be checked
on generators only. Their common kernel is invariant and the
quotient problem is one simultaneous transporter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Short Glue
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {N : Type w} [AddCommGroup N] [DistribMulAction G N]
  (P : Patch G M) (θ : M →+ N) (z : N)

def Compatible (g : G) := (∀ x, θ (g • x) = g • θ x) ∧ θ (P.error g) = g • z-z

def agreements : Subgroup G where
  carrier := {g | P.Compatible θ z g}
  one_mem' := ⟨fun x => by rw [one_smul,one_smul],by rw [P.identity,map_zero,one_smul,sub_self]⟩
  mul_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨fun x => by rw [mul_smul,ha,hb,mul_smul],?_⟩
    rw [P.cocycle,map_add,ea,ha,eb,smul_sub,mul_smul]
    abel
  inv_mem' := by
    rintro a ⟨ha,e⟩
    have k (x : M) : θ (a⁻¹ • x) = a⁻¹ • θ x := by
      calc
        _ = a⁻¹ • (a • θ (a⁻¹ • x)) := (inv_smul_smul _ _).symm
        _ = _ := by rw [← ha,smul_inv_smul]
    refine ⟨k,?_⟩
    rw [P.inverse,map_neg,k,e,smul_sub,inv_smul_smul,neg_sub]

variable {P θ z}

structure Equations (P : Patch G M) (S : List G) (θ : M →+ N) (z : N) : Prop where
  gen : groupOf S = ⊤
  checked : ∀ g ∈ S, P.Compatible θ z g

namespace Equations
variable {S : List G} (E : P.Equations S θ z)
include E

theorem all (g : G) : P.Compatible θ z g := by
  have t : groupOf S ≤ P.agreements θ z :=
    (Subgroup.closure_le _).mpr (fun x hx => E.checked x hx)
  rw [E.gen] at t
  exact t (Subgroup.mem_top _)

theorem stable : InvariantUnder G θ.ker := by
  intro g x h
  rw [AddMonoidHom.mem_ker,(E.all g).1,AddMonoidHom.mem_ker.mp h,smul_zero]

theorem test (g : G) (w : M) :
    P.error g-w ∈ θ.ker ↔ g • z = z + θ w := by
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero,(E.all g).2,sub_eq_iff_eq_add,add_comm (θ w)]

def descend (w : M) (r : {r : Reply G // r.Correct (fun g => g • z = z + θ w)}) :
    (P.bySpace E.stable).Output w := by
  letI := (P.bySpace E.stable).act
  refine ⟨r.val,?_⟩
  intro x
  dsimp only
  have d := (P.bySpace E.stable).down x
  change (P.bySpace E.stable).descend.error x = _ at d
  rw [d]
  exact QuotientAddGroup.eq_iff_sub_mem.trans ((E.test x w).trans (r.property x))

end Equations
end QIso.Gluing.Patch
