import Quasigroup.GraphAction
import Quasigroup.Triple

/-! The projection after one graph comparison detects the entire
kernel on its span. Distinct roots may use distinct lifts. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Gluing
open Module
universe u v w x y
variable {G : Type u} [Group G] {B : Type v} [Group B]
    {k : Type w} [Field k] {D : Type x} [AddCommGroup D] [Module k D]
    [DistribMulAction G D] [SMulCommClass G k D]
    {E : Type y} [AddCommGroup E] [Module k E]

namespace Layer
open Patch
variable {P : Patch G D} {π : G →* B} {T : E →ₗ[k] D} (C : Layer P π T)

theorem dual_active (z : E) (l : Dual k D) : dual (C.shift z) l = l := by
  ext y
  rw [dual_apply,← C.active z y,inv_smul_smul,C.active]

theorem dual_independent (g : G) (z : E) : dual (C.shift z * g) = (dual g : Dual k D → _) :=
  funext fun l => (dual_mul _ _ l).trans (C.dual_active _ _)

omit [SMulCommClass G k D] in
theorem corrected_defect (g : G) (v w : D) (z : E) :
    P.defect (C.shift z*g) v w = P.defect g v w - T z := by
  rw [defect,C.corrected,mul_smul,C.active,defect]
  abel

theorem graph_fix {Y U : Set (Dual k D)} (g : G) (v w : D)
    (onto : dual g '' Y = U) (z : E) :
    P.perm (C.shift z*g) '' graph Y v = graph U w ↔
      ∀ l ∈ U, l (P.defect g v w) = T.dualMap l z := by
  rw [P.graph_test _ _ _ (by rw [C.dual_independent,onto]),C.corrected_defect]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  rw [map_sub,sub_eq_zero]
  rfl

include C

theorem graph_exists {Y U : Set (Dual k D)} (g : G) (v w : D)
    (onto : dual g '' Y = U) :
    (∃ h, π h = π g ∧ P.perm h '' graph Y v = graph U w) ↔
      ∃ z, ∀ l ∈ U, l (P.defect g v w) = T.dualMap l z := by
  constructor
  · rintro ⟨h,base,eq⟩
    obtain ⟨z,rfl⟩ := C.fiber h g base
    exact ⟨z,(C.graph_fix g v w onto z).mp eq⟩
  rintro ⟨z,eq⟩
  exact ⟨_,by rw [map_mul,C.base,one_mul],(C.graph_fix g v w onto z).mpr eq⟩

theorem projected [FiniteDimensional k D] {Y U : Set (Dual k D)} (g : G) (v w : D)
    (onto : dual g '' Y = U) :
    (∃ h, π h = π g ∧ P.perm h '' graph Y v = graph U w) ↔
      P.defect g v w ∈ (detected T U).dualCoannihilator := by
  rw [C.graph_exists g v w onto,correct_list]

theorem kernel_shift (z : E) (l : Dual k D) (t : k) :
    P.perm (C.shift z) (l,t) = (l,t - T.dualMap l z) := by
  change (dual _ l, t + dual _ l (P.error (C.shift z))) = _
  rw [C.dual_active,(P.legal_iff _ _).mp (C.minus z),map_neg,sub_eq_add_neg]
  rfl

end Layer

open Patch
universe i j r s
variable {I : Type i} {J : Type j}
    {X : I → Type r} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    {Y : J → Type s} [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)]
    [DistribMulAction G (Space Y)] [SMulCommClass G k (Space Y)]
    {P : Patch G (Space Y)} {π : G →* B} {T : Space X →ₗ[k] Space Y}

theorem Layer.all_graphs [FiniteDimensional k (Space Y)] (C : Layer P π T)
    (g : G) (v w : Space Y) (a : ℕ)
    (start : Finset I → Set (Dual k (Space Y)))
    (onto : ∀ U : Finset I, U.card ≤ 8*a → dual g '' start U = listed T a U) :
    (∀ U : Finset I, U.card ≤ 8*a → ∃ h, π h = π g ∧
      P.perm h '' graph (start U) v = graph (listed T a U) w) ↔
    P.defect g v w ∈ (Z T a).dualCoannihilator := by
  rw [all_roots]
  exact forall_congr' fun U => forall_congr' fun size => C.graph_exists g v w (onto U size)

end QIso.Gluing
