import Quasigroup.FibrePassInput

/-! There are just two projection problems at a node. At a prescribed lift, use one table of local choices for the corresponding predicate. The existential image refers to a single shared base element. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePass
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
open Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)

inductive Mode where
  | base
  | unary

def target (C : Call V a b O) : Mode → Set C.H
  | .base => C.B.projected
  | .unary => C.D.unaryTest C.B

def projected (C : Call V a b O) (i : Mode) := C.proj '' target C i

theorem closed (C : Call V a b O) (i : Mode) : Consistency.Closed (target C i) := by
  cases i with
  | base => exact C.B.closed
  | unary => exact C.D.unary_closed C.B C.moves

theorem image_closed (C : Call V a b O) (i : Mode) :
    Consistency.Closed (projected C i) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  exact ⟨_,closed C i _ hx _ hy _ hz,by rw [map_mul,map_mul,map_inv]⟩

def sheet (g : C.H) :=
  BatchSlice.scan C.D (fun j : V.Strip a => j.val) (BatchProbe.test t.plan) g

def check (i : Mode) (g : C.H) : Bool :=
  let u := sheet t g
  match i with
  | .base => BatchSlice.base u
  | .unary => (BatchSlice.pick u).isSome

theorem check_iff (i : Mode) (g : C.H) : check t i g = true ↔ C.proj g ∈ projected C i := by
  cases i with
  | base =>
    apply Iff.trans (BatchSlice.base_iff C.localRows (sheet t g))
    exact ⟨fun h => ⟨g,h,rfl⟩,fun ⟨u,h,e⟩ => (C.B.projected_base e).mp h⟩
  | unary =>
    change (BatchSlice.pick (sheet t g)).isSome = true ↔ _
    rw [Option.isSome_iff_ne_none,ne_eq,BatchSlice.denied C.localRows,not_not]
    exact ⟨fun ⟨v,h,u⟩ => ⟨v,u,h⟩,fun ⟨v,u,h⟩ => ⟨v,h,u⟩⟩

theorem independent (i : Mode) {g h : C.H} (e : C.proj g = C.proj h) :
    check t i g = check t i h :=
  Bool.eq_iff_iff.mpr (by rw [check_iff,check_iff,e])

end QIso.FibrePass

