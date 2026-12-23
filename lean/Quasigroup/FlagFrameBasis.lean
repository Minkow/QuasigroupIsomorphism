import Quasigroup.FlagFrameExtension

/-! Realize every proposed subspace image of the same size. Matching bases suffices, regardless of whether the parent transporter uses this proposal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

open Module

theorem subgroup_rep (L M : Flat B) (h : Nat.card M = Nat.card L) :
    ∃ g : AddAut B.V, subImage B.p g L = M := by
  have d : finrank (ZMod B.p) L = finrank (ZMod B.p) M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod B.p),
      Module.natCard_eq_pow_finrank (K := ZMod B.p) (V := L),Nat.card_eq_fintype_card,ZMod.card] at h
    exact Nat.pow_right_injective B.prime.two_le h.symm
  let e := LinearEquiv.ofFinrankEq L M d
  let b := finBasis (ZMod B.p) L
  obtain ⟨g,k⟩ := name_rep B
    (b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective))
    ((b.map e).linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr M.subtype_injective))
  have q : (B.action g).comp L.subtype = M.subtype.comp e.toLinearMap :=
    b.ext (fun i => congrFun k i)
  refine ⟨g,?_⟩
  ext y
  change y ∈ Median.transport g L.toAddSubgroup ↔ y ∈ M
  rw [Median.transport,AddSubgroup.mem_map]
  constructor
  · rintro ⟨x,t,rfl⟩
    have u : g x = (e ⟨x,t⟩).val := LinearMap.congr_fun q ⟨x,t⟩
    exact u.symm ▸ (e ⟨x,t⟩).property
  intro t
  obtain ⟨x,w⟩ := e.surjective ⟨y,t⟩
  exact ⟨x.val,x.property,(LinearMap.congr_fun q x).trans (congrArg Subtype.val w)⟩

end QIso.FlagFrame

