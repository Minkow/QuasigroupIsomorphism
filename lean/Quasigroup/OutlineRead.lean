import Quasigroup.OutlineRestriction
import Quasigroup.FollowAdvance

/-! Read an enlarged record using one joint derivation. The set of point solutions kept by the outer search is precisely the result of the inner problem. -/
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
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
variable (inc : H.S ⊆ H'.S) (tag : Ink δ) (w : Request H'.S)

abbrev tags := (o.ink.meet tag).meet w.ink

def tableOK (e : α ≃ β) := Valid (tags o tag w) a.i t.i A B (a.gate t o) e

omit [Fintype δ] in
theorem read (h : a.Enforces t w) (f : Perm δ) :
    f ∈ (o.advance H' K' inc tag w).rule.accepts ↔
      ∃ e, a.tableOK t o tag w e ∧ a.Over t e f := by
  rw [o.advance_read,h]
  constructor
  · rintro ⟨⟨v,e,g,u,z⟩,r⟩
    refine ⟨e,⟨⟨g,u,(z.gate o u).mpr v⟩,fun x => ?_⟩,z⟩
    rw [← z x]
    exact r.labels _ (a.mem x)
  rintro ⟨e,⟨⟨g,u,v⟩,r⟩,z⟩
  exact ⟨⟨(z.gate o u).mp v,e,g,u,z⟩,z.rows u.prod r⟩

abbrev Trace [Finite V] {k l : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
    (limit : Fintype.card α ≤ 2^l) :=
  Run (tags o tag w) a.i t.i A B (a.gate t o) small limit

variable [Finite V] {k l : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
  (limit : Fintype.card α ≤ 2^l)
  (h : a.Enforces t w)

include h

omit [Finite V] [Fintype δ] in
theorem early (bad : ¬Nonempty (Plan A B (a.gate t o))) :
    (o.advance H' K' inc tag w).rule.accepts = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro f v
  obtain ⟨_,t,_⟩ := (a.read t o inc tag w h _).mp v
  exact bad (Good.planned t.1)

omit [Fintype δ] in
theorem late (r : a.Trace t o tag w small limit) (f : Perm δ) :
    f ∈ (o.advance H' K' inc tag w).rule.accepts ↔
      ∃ e : α ≃ β, r.answer.denotes (e.trans r.p.origin.symm) ∧ a.Over t e f := by
  rw [a.read t o inc tag w h]
  exact exists_congr fun e => and_congr_left' (r.compares e)

end Place

end QIso.Outline

