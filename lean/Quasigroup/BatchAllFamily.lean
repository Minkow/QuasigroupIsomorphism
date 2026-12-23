import Quasigroup.BatchRootSolve

/-! Two tagged lists turn the requirement of one comparison per name into a single family transporter. Surjectivity of the name action supplies the reverse coverage. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

abbrev Key (V : Family P) := ULift.{u} Bool × V.Names
def side (b : ULift.{u} Bool) := if b.down then N else M

def rows (V : Family P) (b : Bool) : List (Key V) :=
  Finset.univ.toList.map (fun x => (ULift.up b,x))

theorem present (b : Bool) (x : Key V) :
    x ∈ rows V b ↔ x.1 = ULift.up b := by
  obtain ⟨⟨t⟩,i⟩ := x
  simp [rows,eq_comm]

def all (g : G) := ∀ i, Allows U M N i (U.names.ρ g i) g

theorem family (g : G) :
    (relation U (side M N)).family (rows V false) (rows V true) g ↔ all U M N g := by
  constructor
  · intro h x
    obtain ⟨⟨b,y⟩,p,t⟩ := h.1 (ULift.up false,x) ((present _ _).mpr rfl)
    have e : b = ULift.up true := (present _ _).mp p
    subst b
    change Allows U M N x y g at t
    obtain ⟨u,z⟩ := t
    rw [z.1]
    exact ⟨u,z⟩
  intro h
  constructor
  · rintro ⟨b,x⟩ e
    have t : b = ULift.up false := (present _ _).mp e
    subst b
    exact ⟨(ULift.up true,_),(present _ _).mpr rfl,h x⟩
  rintro ⟨b,y⟩ e
  have t : b = ULift.up true := (present _ _).mp e
  subst b
  obtain ⟨x,rfl⟩ := (U.names.ρ g).surjective y
  exact ⟨(ULift.up false,x),(present _ _).mpr rfl,h x⟩
end QIso.BatchAll

