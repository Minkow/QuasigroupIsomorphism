import Quasigroup.FibreDrivePull

/-! Maintain a subgroup of the original group over every successive quotient. The section is arbitrary and a list of kernel generators is kept explicitly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000

structure Cover (X Y : Type u) [Group X] [Group Y] where
  U : Type u
  [grp : Group U]
  [size : Finite U]
  incl : U →* X
  inj : Function.Injective incl
  proj : U →* Y
  up : Y → U
  right : ∀ y, proj (up y) = y
  keys : List U
  kernel : groupOf keys = proj.ker

attribute [instance] Cover.grp Cover.size

namespace Cover
variable (p : Cover X Y)

def identity (X : Type u) [Group X] [Finite X] : Cover X X where
  U := X
  incl := MonoidHom.id X
  inj := Function.injective_id
  proj := MonoidHom.id X
  up := id
  right _ := rfl
  keys := []
  kernel := by simp [groupOf]

theorem onto : Function.Surjective p.proj := fun y => ⟨p.up y,p.right y⟩

def pull (S : List Y) := S.map p.up ++ p.keys

theorem generates (S : List Y) :
    groupOf (p.pull S) = (groupOf S).comap p.proj := by
  have u : {x | x ∈ p.pull S} = {x | x ∈ S.map p.up} ∪ {x | x ∈ p.keys} :=
    Set.ext fun _ => List.mem_append
  rw [groupOf,u]
  apply Gluing.generate_lifts p.proj
  · intro x h
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
    change p.proj (p.up y) ∈ groupOf S
    rw [p.right]
    exact Subgroup.subset_closure m
  · have e : p.proj '' {x | x ∈ S.map p.up} = {y | y ∈ S} := by
      ext y
      simp [Set.mem_image,List.mem_map,p.right]
    rw [e,Subgroup.map_comap_eq_self_of_surjective p.onto]
    rfl
  · rw [inf_eq_right.mpr (show p.proj.ker ≤ (groupOf S).comap p.proj by
      intro x h
      change p.proj x ∈ groupOf S
      rw [MonoidHom.mem_ker.mp h]
      exact Subgroup.one_mem _)]
    exact p.kernel

theorem all (S : List Y) (gen : groupOf S = ⊤) : groupOf (p.pull S) = ⊤ := by
  rw [p.generates,gen,Subgroup.comap_top]

theorem length (S : List Y) : (p.pull S).length = S.length + p.keys.length := by
  rw [pull,List.length_append,List.length_map]

end Cover

end QIso.FibreArchive

