import Quasigroup.SiftComplete
import Quasigroup.SiftProgress

/-! Test the input generators and all table products with one
signed letter on the left. Insert the first missing residual. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def candidates (S T : List G) := S ++ edges T (1::T)

def failure (U : List X) (S T : List G) :=
  (candidates S T).findSome? (sift U T)

omit [DecidableEq X] [MulAction G X] in
theorem count (S T : List G) :
    (candidates S T).length = S.length + 2*T.length*(T.length+1) := by
  rw [candidates,List.length_append,edge_count,List.length_cons]

omit [DecidableEq X] [MulAction G X] in
theorem inside (le : groupOf T ≤ groupOf S) (m : g ∈ candidates S T) :
    g ∈ groupOf S := by
  rcases List.mem_append.mp m with h|h
  · exact Subgroup.subset_closure h
  obtain ⟨a,ha,t,mt,rfl⟩ := (edge _).mp h
  exact le ((groupOf T).mul_mem (letters_mem ha) (entry mt))

theorem insert (le : groupOf T ≤ groupOf S) (e : failure U S T = some r) :
    groupOf (r::T) ≤ groupOf S ∧ score U T < score U (r::T) := by
  obtain ⟨g,m,h⟩ := List.exists_of_findSome?_eq_some e
  rw [Short.extend,sup_le_iff]
  exact ⟨⟨(Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
    (in_group le (inside le m) h)),le⟩,progress h⟩

theorem ready (base : Base (⊤ : Subgroup G) U) (le : groupOf T ≤ groupOf S)
    (e : failure U S T = none) : groupOf T = groupOf S ∧ Closed U T := by
  have pass := List.findSome?_eq_none_iff.mp e
  have cl : Closed U T := fun a m t k =>
    pass _ (List.mem_append_right S ((edge _).mpr ⟨a,m,t,k,rfl⟩))
  exact ⟨le_antisymm le ((Subgroup.closure_le _).mpr
    (fun _ m => (member_iff base cl _).mp (pass _ (List.mem_append_left _ m)))),cl⟩

end QIso.Sims
