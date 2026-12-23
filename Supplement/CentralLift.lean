import Supplement.PerfectImages
import Quasigroup.CutCoverKeys

/-!
# A normal central lift of a nonabelian simple section

The derived subgroup itself is used in the ambient group. The kernel
of the restricted projection is its entire center.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Moving Separation Diagonal
universe v
variable {P S L : Type v} [Group P] [Group S] [Group L]

theorem central_derived (π : L →* S) (surj : Function.Surjective π)
    (central : π.ker ≤ center L) (pf : Perfect (⊤ : Subgroup S)) :
    Perfect (⁅(⊤ : Subgroup L),⊤⁆ : Subgroup L) := by
  let M : Subgroup L := ⁅(⊤ : Subgroup L),⊤⁆
  have im : M.map π = ⊤ := by
    rw [show M = ⁅(⊤ : Subgroup L),⊤⁆ from rfl,map_commutator,map_top_of_surjective _ surj]
    exact pf
  have get (x : L) : ∃ y ∈ M, π y = π x :=
    mem_map.mp (show π x ∈ M.map π by rw [im]; trivial)
  have k := Extension.central_iff.mpr central
  refine le_antisymm (commutator_le_self M) (commutator_le.mpr ?_)
  intro x _ y _
  obtain ⟨r,hr,e⟩ := get x
  obtain ⟨s,hs,d⟩ := get y
  rw [Extension.same_left k e.symm,Extension.same_right k d.symm]
  exact commutator_mem_commutator hr hs

theorem central_kernel [IsSimpleGroup S] (na : Nonabelian S)
    (π : L →* S) (surj : Function.Surjective π) (central : π.ker ≤ center L) :
    π.ker = center L := by
  refine le_antisymm central (fun x hx => ?_)
  have z : π x ∈ center S := by
    apply mem_center_iff.mpr
    intro y
    obtain ⟨y,rfl⟩ := surj y
    rw [←map_mul,←map_mul,mem_center_iff.mp hx]
  rwa [centerless na,mem_bot,←MonoidHom.mem_ker] at z

theorem lift_simple [IsSimpleGroup S] (na : Nonabelian S) (N : Subgroup P)
    (π : N →* S) (surj : Function.Surjective π) (central : π.ker ≤ center N) :
    Quasi (⁅N,N⁆ : Subgroup P) ∧
      Function.Surjective (π.comp (inclusion (commutator_le_self N))) := by
  let R := (⁅N,N⁆ : Subgroup P)
  let i := inclusion (commutator_le_self N)
  let φ := π.comp i
  have im : (⊤ : Subgroup R).map i = (⁅(⊤ : Subgroup N),⊤⁆ : Subgroup N) := by
    apply Subgroup.map_injective N.subtype_injective
    rw [map_map,map_commutator,←MonoidHom.range_eq_map,←MonoidHom.range_eq_map,
      N.range_subtype]
    exact R.range_subtype
  have onto : Function.Surjective φ := by
    rw [←MonoidHom.range_eq_top,MonoidHom.range_eq_map,←map_map,im,map_commutator,
      map_top_of_surjective _ surj,Diagonal.perfect na]
  refine ⟨⟨?_,?_⟩,onto⟩
  · apply Subgroup.map_injective (inclusion_injective (commutator_le_self N))
    change (⁅(⊤ : Subgroup R),⊤⁆ : Subgroup R).map i = (⊤ : Subgroup R).map i
    rw [map_commutator,im]
    exact central_derived π surj central (Diagonal.perfect na)
  have k : φ.ker ≤ center R := by
    intro r hr
    apply mem_center_iff.mpr
    intro s
    apply inclusion_injective (commutator_le_self N)
    rw [map_mul,map_mul]
    exact mem_center_iff.mp (central (show i r ∈ π.ker from hr)) (i s)
  have e := central_kernel na φ onto k
  change IsSimpleGroup (R ⧸ center R)
  exact ((QuotientGroup.quotientMulEquivOfEq e.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ onto)).isSimpleGroup

theorem lift_index [Finite P] [IsSimpleGroup S] (na : Nonabelian S) (N : Subgroup P)
    (norm : N.Normal) (π : N →* S) (surj : Function.Surjective π)
    (central : π.ker ≤ center N) {b : ℕ} (order : Nat.card P ≤ b * Nat.card S) :
    ∃ R : Subgroup P, R.Normal ∧ Quasi R ∧ R.index ≤ b := by
  obtain ⟨q,onto⟩ := lift_simple na N π surj central
  let R := (⁅N,N⁆ : Subgroup P)
  refine ⟨R,inferInstance,q,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card R from Nat.card_pos)
  rw [index_mul_card]
  exact order.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective _ onto))

end QIso.Supplement
