import Quasigroup.OutlineProfile

/-! Only colors of arity at most three are required for a preliminary comparison. Each operation uses its own slot. -/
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

structure Match (A : Profile P V) (B : Profile Q W) (d : A.Names ≃ B.Names) (g : V ≃+ W) : Prop where
  zero : d A.zero = B.zero
  sizes : ∀ i, Nat.card (A.Fibre i) = Nat.card (B.Fibre (d i))
  flag : ∀ a, A.flag a ↔ B.flag (g a)
  tie : ∀ a b, A.tie a b ↔ B.tie (g a) (g b)
  token : ∀ i a, A.token i a ↔ B.token (d i) (g a)
  edge : ∀ op i j k, A.edge op i j k ↔ B.edge op (d i) (d j) (d k)

namespace Match
variable (m : Match A B d g)

theorem identity (A : Profile P V) : Match A A (Equiv.refl _) (AddEquiv.refl _) :=
  ⟨rfl,fun _ => rfl,fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩

include m

theorem trans {u : B.Names ≃ C.Names} {v : W ≃+ Y} (t : Match B C u v) :
    Match A C (d.trans u) (g.trans v) :=
  ⟨(congrArg u m.zero).trans t.zero,fun i => (m.sizes i).trans (t.sizes _),
   fun a => (m.flag a).trans (t.flag _),fun a b => (m.tie a b).trans (t.tie _ _),
   fun i a => (m.token i a).trans (t.token _ _),
   fun op i j k => (m.edge op i j k).trans (t.edge _ _ _ _)⟩

theorem symm : Match B A d.symm g.symm := by
  constructor
  · exact (d.symm_apply_eq.mpr m.zero.symm)
  · intro i
    simpa only [apply_symm_apply] using (m.sizes (d.symm i)).symm
  · intro a
    simpa only [AddEquiv.apply_symm_apply] using (m.flag (g.symm a)).symm
  · intro a b
    simpa only [AddEquiv.apply_symm_apply] using (m.tie (g.symm a) (g.symm b)).symm
  · intro i a
    simpa only [apply_symm_apply,AddEquiv.apply_symm_apply] using
      (m.token (d.symm i) (g.symm a)).symm
  intro op i j k
  simpa only [apply_symm_apply] using
    (m.edge op (d.symm i) (d.symm j) (d.symm k)).symm

theorem root (i : A.Names) : i = A.zero ↔ d i = B.zero := by
  rw [← m.zero,d.injective.eq_iff]

theorem membership {x : α} {y : β} (e : d (A.name x) = B.name y) :
    x ∈ A.H.S ↔ y ∈ B.H.S := by
  rw [← A.name_zero,← B.name_zero,m.root,e]

theorem positions {x : α} {y : β} (e : d (A.name x) = B.name y) (a : V) :
    a ∈ A.pos x ↔ g a ∈ B.pos y := by
  rw [← A.token_iff,← B.token_iff,m.token,e]

end Match

end QIso.Outline

