import Quasigroup.CatalogProgram

/-! All decoders use finite lookup. The uniqueness proof is only needed when the key occurs on a genuine assignment. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}

def pick (S : Finset A) (P : A → Prop) : Option A :=
  if h : (S.filter P).Nonempty then some h.choose else none

theorem found {S : Finset A} {P : A → Prop} {x : A}
    (m : x ∈ S) (v : P x) (u : ∀ y ∈ S, P y → y = x) : pick S P = some x := by
  have h : (S.filter P).Nonempty := ⟨x,mem_filter.mpr ⟨m,v⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp h.choose_spec
  rw [pick,dif_pos h,u _ a b]

theorem picked {S : Finset A} {P : A → Prop} {x : A} (h : pick S P = some x) :
    x ∈ S ∧ P x := by
  unfold pick at h
  split at h
  next z =>
    cases Option.some.inj h
    exact mem_filter.mp z.choose_spec
  contradiction

theorem succeeds {S : Finset A} {P : A → Prop} {x : A} (m : x ∈ S) (v : P x) :
    ∃ y, pick S P = some y ∧ P y := by
  have h : (S.filter P).Nonempty := ⟨x,mem_filter.mpr ⟨m,v⟩⟩
  exact ⟨h.choose,by rw [pick,dif_pos h],(mem_filter.mp h.choose_spec).2⟩

end QIso.Catalog

