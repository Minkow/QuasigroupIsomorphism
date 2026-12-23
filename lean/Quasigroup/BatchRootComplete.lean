import Quasigroup.BatchRootSingle

/-! Every valid restriction occurs. The equation is on the row including the old set, regardless of how either whole-carrier permutation was filled elsewhere. -/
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

variable (d : Display U) (g : G) (w : NameBoard.Ready n c ε)
   (top : k ≤ tableZ n ε ^ 6) (low : Cap V M k)

theorem matches_on {e : Perm α} (v : Good U M N i j g e) (hg : Has s g)
    (p : Has (attempt U M N i j a m s d (values i M e)).state g) :
    Set.EqOn ((attempt U M N i j a m s d (values i M e)).supply g p) e (part V i) := by
  let R := (trial U M N i j a m s (values i M e)).data
  let t := R.extent id g p
  have b := (trial_read U M N i j a m s (values i M e) g t).mp (R.reads id g p)
  obtain ⟨f,q,z⟩ := necessary a m v hg
  have same := R.unique (R.reads id g p) ((trial_read U M N i j a m s _ _ _).mpr q)
  intro x hx
  have inGen : x ∈ M.tab.gen (Set.range (source V M i)) := by
    rw [span]
    exact M.tab.seed _ hx
  exact (b.patch.agrees d x hx).trans ((same inGen).trans (z hx))

theorem covers_row {e : Perm α} (p : Good U M N i j g e) :
    ∃ y ∈ (fixed U M N i j a m d g w top low).maps, Set.EqOn y.val e (part V i) := by
  let t := attempt U M N i j a m (some (g,[])) d (values i M e)
  have z : Has t.state g := hit U M N i j a m _ d p (Motion.base _ _)
  obtain ⟨y,h,b⟩ := got t z
  refine ⟨y,List.mem_filterMap.mpr ⟨t,
    List.mem_map.mpr ⟨values i M e,by simp [choices],rfl⟩,h⟩,?_⟩
  rw [b]
  exact matches_on U M N i j a m d g p (Motion.base _ _) z

theorem few_maps :
    (fixed U M N i j a m d g w top low).maps.length ≤ n^k :=
  (List.length_filterMap_le _ _).trans (count_tries U M N i j a m d g [] low)

end QIso.BatchRoot

