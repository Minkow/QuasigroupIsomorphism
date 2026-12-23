import Quasigroup.SlowGrowth

/-! An isomorphism of located tables respecting the known subtables
induces the required identification of translation orbits. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}
namespace Stage
open ZScale
variable [Fintype α] [Fintype β] (H : Stage P) {z : ℕ}

structure Arrow (H : Stage P) (K : Stage Q) where
  e : α ≃ β
  iso : P.Iso Q e
  carrier : e '' (H.S : Set α) = ↑K.S

namespace Arrow
variable {H} {K : Stage Q} (f : Arrow H K)

def back : Arrow K H :=
  ⟨f.e.symm,P.iso_symm Q f.iso,by rw [← f.carrier,f.e.symm_image_image]⟩

omit [Fintype α] [Fintype β] in
include f in
theorem card : H.S.card = K.S.card := by
  rw [← Set.ncard_coe_finset,← Set.ncard_coe_finset,← f.carrier,
    Set.ncard_image_of_injOn f.e.injective.injOn]

omit [Fintype α] [Fintype β] in
theorem reaches (x y : α) : H.relation x y ↔ K.relation (f.e x) (f.e y) := by
  constructor
  · intro h
    have e := P.reach_map Q f.iso h
    rw [f.carrier] at e
    exact e
  intro h
  have e := Q.reach_map P f.back.iso h
  change P.Reach (f.back.e '' ↑K.S) _ _ at e
  rw [f.back.carrier] at e
  simpa [back] using e

def action : H.Orbits ≃ K.Orbits := Quotient.congr f.e f.reaches

omit [Fintype α] [Fintype β] in
theorem name (x : α) : f.action (H.index x) = K.index (f.e x) := rfl

omit [Fintype α] in
theorem zero : f.action H.root = K.root := by
  rw [root,f.name,K.root_iff]
  exact show f.e H.present.choose ∈ (K.S : Set β) from f.carrier ▸
    Set.mem_image_of_mem _ (show H.present.choose ∈ (H.S : Set α) from H.present.choose_spec)

theorem span [DecidableEq β] (T : Finset H.Orbits) :
    (H.spanned T).image f.e = K.spanned (T.image f.action) := by
  have eq : f.e '' {x | H.index x = H.root ∨ H.index x ∈ T} =
      {y | K.index y = K.root ∨ K.index y ∈ T.image f.action} := by
    ext y
    obtain ⟨x,rfl⟩ := f.e.surjective y
    rw [f.e.image_eq_preimage,Set.mem_preimage,f.e.symm_apply_apply]
    simp [← f.name,← f.zero]
  ext y
  obtain ⟨x,rfl⟩ := f.e.surjective y
  rw [show f.e x ∈ (H.spanned T).image f.e ↔ x ∈ H.spanned T by simp,H.member,K.member,← eq,
    ← P.gen_map Q f.iso,f.e.image_eq_preimage,Set.mem_preimage,f.e.symm_apply_apply]

theorem rapid (z : ℕ) (T : Finset H.Orbits) :
    H.Rapid z T ↔ K.Rapid z (T.image f.action) := by
  rw [Rapid,Rapid,← f.zero,show f.action H.root ∈ T.image f.action ↔ H.root ∈ T by simp,
    card_image_of_injective _ f.action.injective,← f.card,← f.span,
    card_image_of_injective _ f.e.injective]

include f in
theorem slow (s : H.Slow z) : K.Slow z := by
  intro T h
  exact s _ ((f.back.rapid _ T).mp h)

def target (s : H.Slow z) : OrbitData Q K.Orbits (bound z) H.S.card where
  index := K.index
  root := K.root
  positive := H.positive
  low i := f.card.trans_le (K.low i)
  high i := (f.slow s).high i |>.trans_eq (congrArg (bound z * ·) f.card.symm)
  prod := (data (f.slow s)).prod
  left := (data (f.slow s)).left
  right := (data (f.slow s)).right

def induced (s : H.Slow z) {A : Finset H.Orbits} {B : Finset K.Orbits}
    (onA : A.image f.action = B) : Correspondence (data s) (f.target s) A B :=
  ⟨f.e,f.iso,⟨f.action,onA⟩,f.zero,f.name⟩

end Arrow
end Stage
end QIso.Geometry
