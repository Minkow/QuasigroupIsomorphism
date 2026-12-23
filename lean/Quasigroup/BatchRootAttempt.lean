import Quasigroup.BatchRootNecessary

/-! Keep a reader for each surviving parameter together with the coset. Both the reader and the charged cost come from the run on this very tuple of images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)
variable (s : State G)

structure Attempt (U : Family.Base V G) (M N : Side α D) (i j : V.Names)
    (s : State G) (n c : ℕ) (ε : ℝ) where
  state : State G
  short : Compact n state
  supply : ∀ g, Has state g → Perm α
  sound : ∀ g h, Has s g ∧ Good U M N i j g (supply g h)
  spent : ℕ
  bound : (spent : ℝ) ≤ ((n+4:ℕ):ℝ)*NameBoard.budget n c ε

variable (w : Display U) (r : Choice V M i)

def attempt : Attempt U M N i j s n c ε := by
  let ticket := gate U i j a m s
  let t := compare U M N i j a m ticket.state r
  let F := fun g h => t.data.extent id g h
  have ok (g : G) (h : Has t.data.out g) : Accept U M N i j a m s r g (F g h) :=
    (trial_read U M N i j a m s r g _).mp (t.data.reads id g h)
  refine ⟨t.data.out,BatchWalk.Track.compact _ _ _ _ _ _ _ _ _ _ _,
    fun g h => (ok g h).send w,fun g h => ⟨(ok g h).allowed.1,(ok g h).good w⟩,
    t.spent + ticket.spent,?_⟩
  rw [Nat.cast_add,show n+4 = (n+3)+1 from rfl,Nat.cast_add,add_mul,Nat.cast_one,one_mul]
  exact add_le_add t.le ticket.paid

theorem hit {g : G} {e : Perm α} (u : Good U M N i j g e) (v : Has s g) :
    Has (attempt U M N i j a m s w (values i M e)).state g := by
  obtain ⟨f,t,_⟩ := necessary a m u v
  exact (trial_iff U M N i j a m s _ _).mpr ⟨f,t⟩
end QIso.BatchRoot

