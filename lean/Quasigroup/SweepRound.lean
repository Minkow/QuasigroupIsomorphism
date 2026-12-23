import Quasigroup.SweepRun

/-! The equality test on pairs of letters is exactly one simultaneous multiplication round. Both old points and old products are retained as distinct positions before descent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
namespace Run
variable (D : Run G A B) (P Q : Table α) (m : G → List G → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)

def Product (P Q : Table α) (A : Set α) (f : Perm α) :=
  ∀ x ∈ A, ∀ y ∈ A, f (P.mul x y) = Q.mul (f x) (f y)

omit [Fintype α] in
theorem value_at {g} {h : Has D.out g}
    (old : ∀ x : ↥A, (D.map.act g h x).val = f x.val)
    (prod : Product P Q A f) (x : Letter A) :
    read Q id (D.map.letters.act g h x) = f (read P id x) := by
  rcases x with x|⟨x,y⟩
  · exact old x
  exact (congrArg₂ Q.mul (old x) (old y)).trans
    (prod _ x.property _ y.property).symm

theorem step_iff (f : Perm α) :
    (D.step P Q m ok).Reads f ↔ D.Reads f ∧ Product P Q A f := by
  constructor
  · rintro ⟨g,h,t⟩
    have val (x : Letter A) :
        read Q id (D.map.letters.act g (D.pre P Q m ok g h) x) = f (read P id x) :=
      (D.compute P Q m ok g h x).symm.trans (t _)
    have points (x : ↥A) : (D.map.act g (D.pre P Q m ok g h) x).val = f x.val :=
      val (.inl x)
    refine ⟨⟨g,_,points⟩,fun x i y j => ?_⟩
    exact (val (.inr (⟨x,i⟩,⟨y,j⟩))).symm.trans
      (congrArg₂ Q.mul (points ⟨x,i⟩) (points ⟨y,j⟩))
  rintro ⟨⟨g,h,t⟩,prod⟩
  have val := D.value_at P Q t prod
  have v : Has (D.step P Q m ok).out g := by
    apply (D.map.letters.reduce_iff (read P id) (read Q id) m ok g).mpr
    refine ⟨h,fun x y => ?_⟩
    rw [val,val]
    exact f.injective.eq_iff.symm
  refine ⟨g,v,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := tag_all (read (A := A) P id) z
  exact (D.compute P Q m ok g v x).trans (val x)

end Run

end QIso.Sweep

