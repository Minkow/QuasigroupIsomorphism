import Quasigroup.FinestDepth

/-! Every normal p-subgroup acts trivially on each irreducible p-module, by the orbit congruence and normality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable (S : Series p G V)

variable (H : Subgroup G)

theorem fixed_iff (x : V) : x ∈ layer H V 1 ↔ ∀ g ∈ H, g • x = x := by
  rw [show (1 : ℕ) = 0+1 from rfl,next]
  simp only [layer_zero,AddSubgroup.mem_bot,sub_eq_zero]

theorem fixed_stable [n : H.Normal] :
    InvariantUnder G (layer H V 1) := by
  intro g x hx
  apply (fixed_iff H _).mpr
  intro t a
  have h := (fixed_iff H x).mp hx _ (n.conj_mem _ a g⁻¹)
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff] at h
  exact h

namespace Constituent
variable (A : Constituent G p)

theorem nonzero_fixed (pg : IsPGroup p H) :
    layer H A.V 1 ≠ ⊥ := by
  have b : Nat.card A.V = p ^ A.size := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
    rfl
  haveI : Finite A.V := Nat.finite_of_card_ne_zero
    (by rw [b]; exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne')
  have u : p ∣ Nat.card A.V := b.symm ▸ dvd_pow_self _ A.positive.ne'
  have r : (0 : A.V) ∈ MulAction.fixedPoints H A.V := fun g => smul_zero g
  obtain ⟨x,t,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point A.V u r
  have v : x ∈ layer H A.V 1 :=
    (fixed_iff H x).mpr (fun g a => MulAction.mem_fixedPoints.mp t ⟨g,a⟩)
  intro e
  rw [e,AddSubgroup.mem_bot] at v
  exact ne v.symm

theorem killed [H.Normal] (pg : IsPGroup p H) (x : A.V) (g : G) (m : g ∈ H) :
    g • x = x := by
  let L := layer H A.V 1
  have full : L = ⊤ := by
    by_contra ne
    apply A.irr
    refine ⟨L.toZModSubmodule p,fun g => fixed_stable H g.val,?_,?_⟩
    · intro e
      exact A.nonzero_fixed H pg ((AddSubgroup.toZModSubmodule p).injective
        (e.trans (OrderIso.map_bot _).symm))
    intro e
    exact ne ((AddSubgroup.toZModSubmodule p).injective (e.trans (OrderIso.map_top _).symm))
  exact (fixed_iff H x).mp (full.ge (AddSubgroup.mem_top _)) g m

end Constituent

end QIso.Finest

