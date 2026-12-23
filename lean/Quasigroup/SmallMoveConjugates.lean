import Quasigroup.SmallMovePool

/-! Compute one whole conjugacy class using the bounded point search. Every base point of this action belongs to the candidate pool. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

variable [DecidableEq G]

def conjugates (S : List G) (b : ℕ) (x : G) :=
  (Records.points S b (Mark.mk x)).map Mark.value

theorem conjugates_nodup (S : List G) (b : ℕ) (x : G) :
    (conjugates S b x).Nodup :=
  (Records.distinct S b (Mark.mk x)).map (by rintro ⟨x⟩ ⟨y⟩ e; exact congrArg Mark.mk e)

variable [Finite G] (gen : groupOf S = ⊤) (closed : stable W)
    {x : G} (m : x ∈ W)

include gen closed m

theorem class_iff {y : G} :
    y ∈ conjugates S W.length x ↔ ∃ g : G, g*x*g⁻¹ = y := by
  have h := marked_orbits (S := [x]) closed
    (fun z a => List.mem_singleton.mp a ▸ m) _ (List.mem_map_of_mem List.mem_cons_self)
  rw [conjugates,List.mem_map]
  constructor
  · rintro ⟨a,u,rfl⟩
    obtain ⟨g,rfl⟩ := Records.reached S W.length (Mark.mk x) u
    exact ⟨g.val,rfl⟩
  rintro ⟨g,rfl⟩
  have ok := Bool.eq_false_iff.mpr (mt (Records.large_iff S W.length (Mark.mk x)).mp
    (not_lt.mpr (room_restrict h S)))
  exact ⟨_,Records.all_reached S W.length _ ok ⟨⟨g,gen.ge (mem_top _)⟩,rfl⟩,rfl⟩

theorem self_class : x ∈ conjugates S W.length x :=
  (class_iff gen closed m).mpr ⟨1,by simp⟩

theorem class_sub {y : G} (h : y ∈ conjugates S W.length x) : y ∈ W := by
  obtain ⟨g,rfl⟩ := (class_iff gen closed m).mp h
  exact closed x m g

theorem class_stable : stable (conjugates S W.length x) := by
  intro y h g
  obtain ⟨a,rfl⟩ := (class_iff gen closed m).mp h
  exact (class_iff gen closed m).mpr ⟨g*a,by simp only [mul_inv_rev,mul_assoc]⟩

theorem class_group :
    groupOf (conjugates S W.length x) = normalClosure {x} := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro y h
    obtain ⟨g,rfl⟩ := (class_iff gen closed m).mp h
    exact (inferInstance : (normalClosure ({x} : Set G)).Normal).conj_mem
      x (subset_normalClosure rfl) g
  apply (Subgroup.closure_le _).mpr
  intro y hy
  obtain ⟨z,hz,a⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨g,hg⟩ := isConj_iff.mp a
  rw [Set.mem_singleton_iff] at hz
  subst z
  exact subset_closure ((class_iff gen closed m).mpr ⟨g,hg⟩)

end QIso.SmallMove

