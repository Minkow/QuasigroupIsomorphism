import Quasigroup.FibreWindowLift
import Quasigroup.FibreWindowList
import Quasigroup.PositionTour
import Quasigroup.StateImage
import Quasigroup.BranchCount

/-! Generate the inverse image of an arbitrary incoming subgroup inside a root stabilizer. Project its generators only after intersecting. -/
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

variable [DecidableEq I] {d : ℕ} {R : Finset I}
open FibreArchive

variable [Finite I] (P : Lift π) (T : List π.range) (i : Index I d)

instance instList (d : ℕ) [Finite I] : Fintype (Index I d) :=
  rootList I d

def part (T : List π.range) (i : Index I d) :=
  (groupOf T).comap π.rangeRestrict ⊓ S.stabilizer i.val

def fixedKeys : List H := by
  letI := action S d
  exact Position.generators (P.pull T) i

theorem fixedGroup : groupOf (fixedKeys S P T i) = part S T i := by
  letI := action S d
  rw [fixedKeys,Position.stab,part,P.exact_pull]
  congr 1
  ext g
  exact moves S g i i

omit [Finite I] in
def restrict (i : Index I d) : part S T i →* S.Over i.val :=
  (S.proj i.val).comp (Subgroup.inclusion (show part S T i ≤ S.stabilizer i.val from inf_le_right))

def keysAt := (Patch.subgroupList _ _ (fixedGroup S P T i)).map (restrict S T i)

theorem keys_spec (q : S.Over i.val) :
    q ∈ groupOf (keysAt S P T i) ↔ down S i.val q ∈ groupOf T := by
  rw [keysAt,Sims.project,Patch.subgroup_gen,Subgroup.mem_map]
  constructor
  · rintro ⟨s,_,rfl⟩
    exact s.property.1
  intro m
  obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (S.hidden i.val) q
  exact ⟨⟨s.val,m,s.property⟩,Subgroup.mem_top _,rfl⟩

theorem keys_bound : (keysAt S P T i).length ≤ 2*(P.pull T).length*Nat.card (Index I d) := by
  letI := action S d
  rw [keysAt,List.length_map,Patch.subgroup_length,Nat.card_eq_fintype_card]
  exact Position.gen_bound (P.pull T) i

end QIso.FibreWindow

