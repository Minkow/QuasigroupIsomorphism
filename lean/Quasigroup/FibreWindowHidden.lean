import Quasigroup.RootQuotient
import Quasigroup.FibreLinearAxes
import Quasigroup.FibreArchiveCover

/-! Generate the subgroup of invisible translations directly from off-root columns. In-root columns are set to zero. The list size is a sum of coordinate orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] (R : Finset I) [Fintype I] [∀ i, Finite (E i)]

def block (a : Σ i, E i) : Space E :=
  if a.1 ∈ R then 0 else Pi.single a.1 a.2

def keys : List (S.stabilizer R) :=
  (BatchSlice.list (Σ i, E i)).map (fun z => S.place R (block R z))

theorem key_length : (keys S R).length = ∑ i, Nat.card (E i) := by
  rw [keys,List.length_map,BatchSlice.size,Nat.card_sigma]

omit [Fintype I] [∀ i, Finite (E i)] in
theorem away (a : Σ i, E i) : Gluing.read (ZMod p) E R (block R a) = 0 := by
  unfold block
  split
  · exact map_zero _
  rename_i h
  funext j
  exact Pi.single_eq_of_ne (show j.val ≠ a.fst from fun e => h (e ▸ j.property)) _

theorem in_keys (x : Space E) (h : Gluing.read (ZMod p) E R x = 0) (i : I) :
    S.place R (Pi.single i (x i)) ∈ keys S R := by
  refine List.mem_map.mpr ⟨⟨i,x i⟩,BatchSlice.present _,?_⟩
  dsimp only [block]
  split
  · rename_i m
    have w : x i = 0 := congrFun h ⟨_,m⟩
    rw [w,Pi.single_zero]
  rfl

theorem generate : groupOf (keys S R) = S.hidden R := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,away R a,rfl⟩
  rintro _ ⟨x,h,rfl⟩
  have all (T : Finset I) : S.place R (∑ i ∈ T, Pi.single i (x i)) ∈ groupOf (keys S R) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [sum_empty,show S.place R 0 = 1 from Subtype.ext N.zero]
      exact Subgroup.one_mem _
    | @insert i T m ih =>
      rw [sum_insert m,show ∀ y z, S.place R (y+z) = S.place R y * S.place R z from
        fun _ _ => Subtype.ext (N.add _ _)]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (in_keys S R x h i)) ih
  simpa only [Gluing.sum_singles] using all univ

end QIso.FibreWindow

