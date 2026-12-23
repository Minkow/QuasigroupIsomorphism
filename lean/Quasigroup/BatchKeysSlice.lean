import Quasigroup.BatchMoveChange

/-! At the identity, retain the action of one successful branch on its own class and the identity everywhere else. This yields one generator of the kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)

abbrev paint (P : Table α) (f : α → D) := (original P f).paint
abbrev Row := Maps U (original P f) (original P f) i (U.names.ρ 1 i) 1

variable (x : Row U f i)

def atRow (j : V.Names) : Perm α := if j = i then x.val else 1

omit [Fintype α] in
theorem atRow_ok : U.Compatible 1 (atRow U f i x j) ∧
    Test P P (paint P f) (paint P f) (atRow U f i x j) (part V j) := by
  by_cases e : j = i
  · subst j
    rw [atRow,if_pos rfl]
    exact x.property.2
  rw [atRow,if_neg e]
  exact ⟨U.identity,Test.localize (Global.refl _ _) _⟩

def slice : Perm α :=
  NameCache.freeze (Family.Base.patch (p := atRow U f i x) (fun j => (atRow_ok U f i j x).1))

theorem action (y : α) : slice U f i x y = if V.label y = i then x.val y else y := by
  rw [slice,NameCache.freeze_eq,Family.Base.patched,atRow]
  split <;> rfl

theorem legal : ((1 : G),slice U f i x) ∈ U.single (paint P f) := by
  let t := fun j => (atRow_ok U f i j x).1
  rw [slice,NameCache.freeze_eq]
  exact ⟨Family.Base.patch_ok t,fun j =>
    (atRow_ok U f i j x).2.congr (Family.Base.agreement t j)⟩

def elt : (U.base (paint P f)).ker := ⟨⟨_,legal U f i x⟩,rfl⟩

end QIso.BatchKeys

