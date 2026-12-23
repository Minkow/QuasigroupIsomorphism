import Quasigroup.OutlinePaint

/-! A preliminary failure and a genuine joint derivation are the only cases. Count the inner nodes and interpret the complete coset on points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
variable {δ : Type v} (c : Follow.Ink δ) (i : α → δ) (j : β → δ)
variable [Finite V] {k l m : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
  (limit : Fintype.card α ≤ 2^l)

structure Run (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root)
    (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
    (limit : Fintype.card α ≤ 2^l) where
  p : Plan A B D
  m : ℕ
  answer : Reply (Perm α)
  sub : p.base.Derive (source c i) Q (target c j) p.origin small limit (le_refl 3) m answer

theorem Plan.run (p : Plan A B D) :
    Nonempty (Run c i j A B D small limit) := by
  obtain ⟨m,w,h⟩ := p.base.derive (source c i) small Q (target c j) p.origin limit (le_refl 3)
  exact ⟨p,m,w,h⟩

namespace Run
variable {c i j small limit} (r : Run c i j A B D small limit)

theorem count : r.m ≤ 3 + 6*(l*k*Fintype.card α) := r.sub.count

theorem correct (f : Perm α) :
    Valid c i j A B D (f.trans r.p.origin) ↔ r.answer.denotes f :=
  (r.p.allowed c i j f).symm.trans (r.sub.correct (fun _ => show 1 ≤ 3 from by decide) f)

theorem compares (e : α ≃ β) :
    Valid c i j A B D e ↔ r.answer.denotes (e.trans r.p.origin.symm) := by
  have eq : (e.trans r.p.origin.symm).trans r.p.origin = e := by ext; simp
  rw [← r.correct,eq]

end Run

end QIso.Outline

