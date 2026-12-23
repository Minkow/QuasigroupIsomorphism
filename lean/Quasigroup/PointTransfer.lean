import Quasigroup.PointStable

/-! Each new signature is an old class and a subset of a set of
ordered pairs of old classes with position tags. Its transport is
forced entirely by the old class bijection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

variable {S : Set α} {T : Set β} {E : Setoid α} {F : Setoid β} {e d : α ≃ β}

structure Transport (P : Table α) (Q : Table β) (S : Set α) (T : Set β) (E : Setoid α)
    (F : Setoid β) (e : α ≃ β) : Prop where
  iso : P.Iso Q e
  base : ∀ x, x ∈ S ↔ e x ∈ T
  labels : ∀ x y, E x y ↔ F (e x) (e y)

namespace Transport
variable (p : Transport P Q S T E F e)

def action (p : Transport P Q S T E F e) : Quotient E ≃ Quotient F := Quotient.congr e p.labels

def codes (p : Transport P Q S T E F e) : Code E ≃ Code F :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr p.action p.action)

theorem observations (x : α) :
    p.codes '' observe P S E x = observe Q T F (e x) := by
  ext u
  obtain ⟨⟨op,i,j⟩,rfl⟩ := p.codes.surjective u
  rw [p.codes.image_eq_preimage,Set.mem_preimage,p.codes.symm_apply_apply]
  constructor
  · rintro ⟨h,a,b,f,g,t⟩
    exact ⟨mt (p.base x).mpr h,e a,e b,congrArg p.action f,congrArg p.action g,
      ((Slot.equivariant p.iso op a b).symm.trans (congrArg e t))⟩
  rintro ⟨h,a,b,f,g,t⟩
  obtain ⟨x',rfl⟩ := e.surjective a
  obtain ⟨y',rfl⟩ := e.surjective b
  exact ⟨mt (p.base x).mp h,x',y',p.action.injective f,p.action.injective g,
    e.injective ((Slot.equivariant p.iso op x' y').trans t)⟩

include p

theorem next : Transport P Q S T (refine P S E) (refine Q T F) e := by
  refine ⟨p.iso,p.base,?_⟩
  intro x y
  simp only [refine,Setoid.inf_iff_and,Setoid.ker_def,p.labels,
    ← p.observations,Set.image_injective.mpr p.codes.injective |>.eq_iff]

theorem round (j : ℕ) : Transport P Q S T (atRound P S E j) (atRound Q T F j) e := by
  induction j with
  | zero => exact p
  | succ j ih => rw [step,step]; exact ih.next

theorem determines (q : Transport P Q S T E F d) (same : ∀ x, F (e x) (d x)) :
    p.action = q.action := by
  ext i
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  exact Quotient.sound (s := F) (same x)

theorem next_same (q : Transport P Q S T E F d) (same : ∀ x, F (e x) (d x)) (x : α) :
    refine Q T F (e x) (d x) := by
  have eq : p.codes = q.codes := by unfold codes; rw [p.determines q same]
  exact ⟨same x,(p.observations x).symm.trans (by rw [eq,q.observations])⟩

theorem follows (q : Transport P Q S T E F d) (same : ∀ x, F (e x) (d x)) (j : ℕ) :
    ∀ x, atRound Q T F j (e x) (d x) := by
  induction j with
  | zero => exact same
  | succ j ih =>
    rw [step]
    exact (p.round j).next_same (q.round j) ih

theorem done [Fintype α] [Fintype β] : Transport P Q S T (final P S E) (final Q T F) e := by
  rw [final,final,Fintype.card_congr e]
  exact p.round _

end Transport
end QIso.Glue
