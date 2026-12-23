import Quasigroup.BatchKeysProfile

/-! List the localized permutations, adding the identity base component. Only the selected row is retained, so the number of candidates is additive over the names. -/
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
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)

abbrev Grid (n c : ℕ) (ε : ℝ) := TableOf U (original P f) (original P f) 1 n c ε

def pieces (B : Grid U f n c ε) : List (G × Perm α) :=
  (deck V).entries.flatMap (fun i => (B.get i).maps.map (fun x => (1,slice U f i x)))

def grid : Grid U f n c ε := table U (original P f) (original P f) a m d w top low 1

theorem listed (B : Grid U f n c ε) (x : Row U f i) (h : x ∈ (B.get i).maps) :
    ((1 : G),slice U f i x) ∈ pieces U f B :=
  List.mem_flatMap.mpr ⟨i,(deck V).all i,List.mem_map.mpr ⟨x,h,rfl⟩⟩

theorem sound (B : Grid U f n c ε) :
    groupOf (pieces U f B) ≤ U.single (paint P f) ⊓ (MonoidHom.fst G (Perm α)).ker := by
  apply (Subgroup.closure_le _).mpr
  intro z h
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact ⟨legal U f i x,rfl⟩

theorem coverage (z : K U f) :
    ∃ x : Row U f i, x ∈ ((grid U f a m d w top low).get i).maps ∧
      Set.EqOn x.val (U.point (paint P f) z.val) (part V i) := by
  rw [grid,at_name]
  exact covers_row _ _ _ _ _ _ _ _ _ _ _ _ (match_row U f i z)

end QIso.BatchKeys

