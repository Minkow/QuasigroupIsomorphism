import Quasigroup.ScalarCocycle

/-! Average an affine fixed point over left cosets of a subgroup.
The subgroup need not be normal and only its index must be prime
to the characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

variable {H : Subgroup G} {z : V}

def PrincipalOn (H : Subgroup G) (z : V) := ∀ g ∈ H, P.error g = g • z - z
def Principal := ∃ z : V, ∀ g : G, P.error g = g • z-z

variable {P} (e : P.PrincipalOn H z)
include e

theorem affine_eq {a b : G} (same : a⁻¹*b ∈ H) :
    a • z - P.error a = b • z - P.error b := by
  have h := e _ same
  rw [P.cocycle,P.inverse,←smul_neg,←smul_add,mul_smul] at h
  have k := congrArg (fun v => a • v) h
  dsimp only at k
  rw [smul_sub,smul_inv_smul,smul_inv_smul] at k
  calc
    _ = a • z + (-P.error a + P.error b) - P.error b := by abel
    _ = _ := by rw [k]; abel

def orbitMap : G ⧸ H → V :=
  Quotient.lift (s := QuotientGroup.leftRel H) (fun a => a • z-P.error a) (fun _ _ r => affine_eq e (QuotientGroup.leftRel_apply.mp r))

theorem orbit_law (g : G) (x : G ⧸ H) :
    g • orbitMap e x = orbitMap e (g • x) + P.error g := by
  induction x using QuotientGroup.induction_on with
  | _ a =>
    change g • (a • z - P.error a) = (g*a) • z - P.error (g*a) + P.error g
    rw [P.cocycle,smul_sub,mul_smul]
    abel

theorem orbit_sum [Fintype (G ⧸ H)] (g : G) :
    g • (∑ x, orbitMap e x) - (∑ x, orbitMap e x) =
      H.index • P.error g := by
  have t := Equiv.sum_comp (MulAction.toPerm g) (orbitMap e)
  have se := map_sum (DistribMulAction.toAddMonoidHom V g) (orbitMap e) Finset.univ
  simp only [MulAction.toPerm_apply] at t
  simp only [DistribMulAction.toAddMonoidHom_apply] at se
  simp only [se,orbit_law,Finset.sum_add_distrib,t,Finset.sum_const,Finset.card_univ,
    add_sub_cancel_left,Subgroup.index,Nat.card_eq_fintype_card]

variable [vec : Module (ZMod p) V]
include vec

theorem average_cosets [Finite (G ⧸ H)] (good : ¬ p ∣ H.index) : P.Principal := by
  letI := Fintype.ofFinite (G ⧸ H)
  let S := ∑ x, orbitMap e x
  have h := mt (ZMod.natCast_eq_zero_iff H.index p).mp good
  refine ⟨(H.index : ZMod p)⁻¹ • S,fun g => ?_⟩
  have lin (a : ZMod p) : g • (a • S) = a • (g • S) :=
    map_smul ((DistribMulAction.toAddMonoidHom V g).toZModLinearMap p) a S
  rw [lin,← smul_sub,show g • S-S = _ from orbit_sum e g,←Nat.cast_smul_eq_nsmul (ZMod p),
    inv_smul_smul₀ h]

end QIso.Gluing.Patch
