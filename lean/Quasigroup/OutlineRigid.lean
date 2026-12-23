import Quasigroup.OutlineMatch

/-! Rigidity without a point isomorphism. Knowing the action on the auxiliary coordinates determines the entire permutation of refined names. -/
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
namespace Match
variable {p : Perm A.Names} {t : V ≃+ V} (u : Match A A p t)

include u in
theorem subset {E : Setoid α} (same : ∀ x y, p (A.name x) = A.name y → E x y)
    {x y : α} (e : p (A.name x) = A.name y) :
    observe P (↑A.H.S) E x ⊆ observe P (↑A.H.S) E y := by
  rintro ⟨op,i,j⟩ ⟨o,a,b,h,k,rfl⟩
  have w := mt (u.membership e).mpr o
  have edge := (u.edge op (A.name a) (A.name b) (A.name (Slot.eval P op a b))).mp
    ⟨a,b,rfl,rfl,rfl⟩
  rw [e] at edge
  obtain ⟨c,d,v,z,r⟩ := A.locate op _ _ y w edge
  exact ⟨w,c,d,(Quotient.sound (s := E) (same a c v.symm)).symm.trans h,
    (Quotient.sound (s := E) (same b d z.symm)).symm.trans k,r⟩

include u in
theorem rounds (fixed : ∀ a, t a = a) (n : ℕ) :
    ∀ x y, p (A.name x) = A.name y → atRound P ↑A.H.S A.E n x y := by
  induction n with
  | zero =>
    intro x y h
    apply (A.colors x y).mpr
    exact ⟨u.membership h,Set.ext fun a => by simpa only [fixed] using u.positions h a⟩
  | succ n ih =>
    intro x y h
    rw [step,refine,Setoid.inf_iff_and,Setoid.ker_def]
    refine ⟨ih x y h,Set.Subset.antisymm (u.subset ih h) ?_⟩
    refine u.symm.subset (fun a b k => ?_) (p.symm_apply_eq.mpr h.symm)
    exact (atRound P ↑A.H.S A.E n).symm (ih b a (p.symm_apply_eq.mp k).symm)

include u in
theorem rigid (fixed : ∀ a, t a = a) (i : A.Names) : p i = i := by
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
  obtain ⟨y,h⟩ := Quotient.mk_surjective (p (A.name x))
  exact h.symm.trans ((A.part.eq_name x y).mpr
    (u.rounds fixed (Fintype.card α) x y h.symm)).symm

theorem unique {e : A.Names ≃ B.Names} (m : Match A B d g) (w : Match A B e g) :
    d = e := by
  apply Equiv.ext
  intro i
  have k := (m.trans w.symm).rigid (fun a => g.symm_apply_apply a) i
  exact (e.symm_apply_eq.mp k)

end Match

end QIso.Outline

