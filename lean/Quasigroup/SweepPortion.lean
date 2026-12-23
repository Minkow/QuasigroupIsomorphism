import Quasigroup.SweepOneRoot

/-! Any single representative of a named orbit generates the same enlargement, including when the name is repeated or the orbit was already generated. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
open Agenda
variable {I : Type v}
namespace Names
variable (H : Stage P) (src : I → H.Orbits)

def point (i : I) := (H.onto (src i)).choose
omit [Fintype α] in
theorem point_in (i : I) : H.index (point H src i) = src i := (H.onto (src i)).choose_spec

def portion (l : List I) := expand H (l.map src).toFinset

theorem nil : (portion H src []).S = H.S := H.empty

theorem mono {a b : List I} (t : a ⊆ b) : (portion H src a).S ⊆ (portion H src b).S := by
  apply H.expansion_le
  intro i h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (t hx))

theorem appears {l : List I} {i : I} (t : i ∈ l) : point H src i ∈ (portion H src l).S :=
  H.contains_name (by rw [point_in]; exact List.mem_toFinset.mpr (List.mem_map_of_mem t))

theorem inserting (l : List I) (i : I) {x : α} (v : H.index x = src i) :
    P.gen (insert x ((portion H src l).S : Set α)) = ↑(portion H src (i::l)).S := by
  change P.gen (insert x (H.spanned (l.map src).toFinset : Set α)) =
    ↑(H.spanned (List.map src (i::l)).toFinset)
  rw [List.map_cons,List.toFinset_cons]
  apply Set.Subset.antisymm
  · exact P.gen_le (H.saturated _) (Set.insert_subset
      (H.contains_name (mem_insert.mpr (Or.inl v))) (H.expansion_le _ (subset_insert _ _)))
  let T := (l.map src).toFinset
  let X := insert x (H.spanned T : Set α)
  have init : (H.S : Set α) ⊆ P.gen X :=
    fun _ h => P.seed _ (Or.inr (H.contains T h))
  intro z hz
  apply P.gen_le (P.gen_closed X) _ (H.member.mp hz)
  intro y e
  rcases e with zero|h
  · exact init ((H.root_iff y).mp zero)
  rcases mem_insert.mp h with name|prev
  · exact (P.reach_inside init (P.gen_closed X)
      (H.same.mp (v.trans name.symm))).mp (P.seed _ (Or.inl rfl))
  exact P.seed _ (Or.inr (H.contains_name prev))

end Names

end QIso.Sweep

