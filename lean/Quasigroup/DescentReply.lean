import Quasigroup.AffineDescent

/-! What a quotient reply provides. Its generators describe the
projection of the zero set modulo the subspace. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {P : Patch G M} {π : G →* B} {D : AddSubgroup M}

namespace Reduction
variable (T : P.Reduction π D) {w : M} {u : B} {S : Set B}

def Success (w : M) (u : B) (S : Set B) : Prop :=
  ∀ g, P.error g - w ∈ D ↔ π g ∈ coset u (Subgroup.closure S)

theorem read {a : T.Output w} (h : a.val = Reply.yes u S) :
    Success (P := P) (π := π) (D := D) w u S :=
  fun g => (T.answers a g).symm.trans (by rw [h]; rfl)

theorem at_representative (h : Success (P := P) (π := π) (D := D) w u S) :
    P.error (T.raise u) - w ∈ D := by
  rw [h,T.lifts]
  exact mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩

include T in
theorem source (h : Success (P := P) (π := π) (D := D) w u S) (g : G) :
    π g ∈ Subgroup.closure S ↔ P.error g ∈ D := by
  let v := T.raise u
  have hv := T.at_representative h
  have a : P.error (v*g) - w ∈ D ↔ π g ∈ Subgroup.closure S := by
    rw [h,map_mul,T.lifts]
    change u⁻¹*(u*π g) ∈ Subgroup.closure S ↔ _
    rw [inv_mul_cancel_left]
  rw [← a]
  have eq : P.error (v*g) - w = P.error v - w + v • P.error g := by
    rw [P.cocycle]
    abel
  rw [eq]
  constructor
  · intro t
    have k := D.sub_mem t hv
    rw [add_sub_cancel_left] at k
    simpa only [inv_smul_smul] using T.stable v⁻¹ _ k
  exact fun t => D.add_mem hv (T.stable v _ t)

def finish (w : M) (a : T.Output w)
    (yes : ∀ u S, Success (P := P) (π := π) (D := D) w u S → P.Solution w) :
    P.Solution w := by
  cases e : a.val with
  | no =>
    refine ⟨.no,Reply.rejected.mpr ?_⟩
    rintro ⟨g,rfl⟩
    have bad := (T.answers a g).mpr (by rw [sub_self]; exact D.zero_mem)
    rw [e] at bad
    exact bad.elim
  | yes u S => exact yes u S (T.read e)

end Reduction

theorem subtype_generates (H : Subgroup G) {S : Set G} (h : Subgroup.closure S = H) :
    Subgroup.closure (H.subtype ⁻¹' S) = ⊤ := by
  have inside : S ⊆ Set.range H.subtype := by
    intro x hx
    have hx' : x ∈ H := by rw [← h]; exact Subgroup.subset_closure hx
    exact ⟨⟨x,hx'⟩,rfl⟩
  apply Subgroup.map_injective H.subtype_injective
  rw [MonoidHom.map_closure,Set.image_preimage_eq_of_subset inside,h]
  exact (H.range_subtype.symm.trans (MonoidHom.range_eq_map _))

end QIso.Gluing.Patch
