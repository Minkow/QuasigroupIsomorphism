import Quasigroup.FibreLiftState
import Quasigroup.BatchSliceScan
import Quasigroup.PrimaryProduct

/-! Flatten the coordinate lists over the disjoint union of axes. The generated subgroup is the image of the direct product, including for nonabelian coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
open Active BatchSlice Finset
variable {I : Type w} [Fintype I] {K : I → Type t} [∀ i, Group (K i)]
    {J : Type r} {strip : J → Finset I}
    {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

variable (D : Extension K π) (T : ∀ i, List (K i))

def singles : List H :=
  (univ : Finset I).toList.flatMap fun i =>
    (T i).map (fun x => D.shift (Pi.mulSingle i x))

theorem entries :
    {x | x ∈ singles D T} = D.shift '' (Primary.Product.lift (fun i => {x | x ∈ T i})) := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,p⟩ := List.mem_flatMap.mp h
    obtain ⟨y,e,rfl⟩ := List.mem_map.mp p
    exact ⟨_,Set.mem_iUnion.mpr ⟨i,y,e,rfl⟩,rfl⟩
  rintro ⟨u,p,rfl⟩
  obtain ⟨i,y,e,rfl⟩ := Set.mem_iUnion.mp p
  exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨y,e,rfl⟩⟩

theorem product {U : ∀ i, Subgroup (K i)} (whole : ∀ i z, z ∈ T i ↔ z ∈ U i) :
    groupOf (singles D T) = (Subgroup.pi Set.univ U).map D.shift := by
  have e : ∀ i, {x | x ∈ T i} = (U i : Set (K i)) := fun i => Set.ext (whole i)
  rw [groupOf,entries,←MonoidHom.map_closure,Primary.Product.image]
  simp_rw [e,Subgroup.closure_eq]

theorem length {M : ℕ} (small : ∀ i, (T i).length ≤ M) :
    (singles D T).length ≤ Nat.card I * M := by
  simp only [singles,List.length_flatMap,List.length_map,Finset.sum_map_toList]
  simpa only [sum_const,card_univ,smul_eq_mul, Nat.card_eq_fintype_card] using
    (sum_le_sum (s := (univ : Finset I)) (fun i _ => small i))

end QIso.FibreLift

