import Quasigroup.ConcentrateExtent
import Quasigroup.ThinningOutput

/-! Use the annihilator itself as a short list. Its cardinality is exactly the index and it transports under the contragredient action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast Shifts
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]

def ann (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (U : AddSubgroup X) :=
  univ.filter fun f : X →+ ZMod p => U ≤ f.ker

theorem ann_size : (ann p U).card = U.index := by
  let q := QuotientAddGroup.mk' U
  letI : Module (ZMod p) (X ⧸ U) :=
    AddCommGroup.zmodModule fun x => by
      obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
      have y : p • a = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
      rw [← map_nsmul,y,map_zero]
  letI : Fintype (X ⧸ U) := Fintype.ofFinite _
  let g := fun f : (X ⧸ U) →+ ZMod p => f.comp q
  have inj : Function.Injective g := by
    intro f h e
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective U x
    exact DFunLike.congr_fun e a
  have h : ann p U = univ.image g := by
    ext f
    simp only [ann,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun u => ⟨QuotientAddGroup.lift U f u,rfl⟩
    rintro ⟨a,rfl⟩ x hx
    change a (q x) = 0
    rw [show q x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx,map_zero]
  rw [h,card_image_of_injective _ inj,card_univ,row_count,← Nat.card_eq_fintype_card]
  rfl

theorem ann_move (e : X ≃+ Y) :
    Energy.carries (Thinning.dualMap p e).toEquiv (ann p U) (ann p (Median.transport e U)) := by
  intro f
  have q (x : X) : (Thinning.dualMap p e).toEquiv f (e x) = f x :=
    Cluster.square e (AddEquiv.refl _) f x
  simp only [ann,mem_filter,mem_univ,true_and]
  constructor
  · intro h x y
    rw [AddMonoidHom.mem_ker,← q]
    exact h (AddSubgroup.mem_map.mpr ⟨x,y,rfl⟩)
  intro h y a
  obtain ⟨x,v,rfl⟩ := AddSubgroup.mem_map.mp a
  exact (q x).trans (h v)

end QIso.Concentration

