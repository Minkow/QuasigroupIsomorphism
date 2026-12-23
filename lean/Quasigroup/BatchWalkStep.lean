import Quasigroup.BatchWalkLimit

/-! Retain the parameter when descending to products. A read specifies the point values of that same parameter, including when the visible action has a kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open Grow
variable [Fintype α] [Fintype β] {A : Set α} {B : Set β}
   (P : Table α) (Q : Table β)
   (a : Access G n c ε) (m : Room α n)

namespace Track
variable (T : Track G ↥A ↥B)

def expandPerm {I J : Type u} (e : I ≃ J) : (I ⊕ I × I) ≃ (J ⊕ J × J) :=
  sumCongr e (prodCongr e e)

def letters : Track G (Letter A) (Letter B) where
  out := T.out
  maps := {
    act := fun g h => expandPerm (T.maps.act g h)
    triple := T.maps.letters.triple
  }

def Product (P : Table α) (Q : Table β) (A : Set α) (f : α → β) :=
  ∀ x ∈ A, ∀ y ∈ A, f (P.mul x y) = Q.mul (f x) (f y)

omit [Fintype α] [Fintype β] in
theorem reads_letters (g : G) (f : α → β) :
    T.letters.Binds g (read P id) (read Q id) f ↔ T.Reads g f ∧ Product P Q A f := by
  constructor
  · rintro ⟨h,v⟩
    have u (x : ↥A) : (T.maps.act g h x).val = f x.val := v (.inl x)
    refine ⟨⟨h,u⟩,fun x r y t => ?_⟩
    exact (v (.inr (⟨x,r⟩,⟨y,t⟩))).symm.trans (congrArg₂ Q.mul (u ⟨x,r⟩) (u ⟨y,t⟩))
  rintro ⟨⟨h,u⟩,w⟩
  refine ⟨h,?_⟩
  rintro (x|⟨x,y⟩)
  · exact u x
  exact (congrArg₂ Q.mul (u x) (u y)).trans (w _ x.property _ y.property).symm

def step : Bill (Track G ↥(more P A) ↥(more Q B)) 1 n c ε :=
  T.letters.cut a (read P id) (read Q id) (m.letters ε A)

theorem step_read (g : G) (f : α → β) :
    (T.step P Q a m).data.Reads g f ↔
      (T.Reads g f ∧ Product P Q A f) ∧ Set.InjOn f (more P A) := by
  rw [step,cut_read,reads_letters]
  exact Iff.rfl
end Track
end QIso.BatchWalk

