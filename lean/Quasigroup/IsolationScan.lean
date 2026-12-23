import Quasigroup.IsolationCompress

/-! A small exhaustive, executable branch solver. Its only purpose is to check the coset machinery independently of the fast branch solvers. -/
set_option autoImplicit false
namespace QIso.Isolation
open Subgroup Short Schreier Glue Shifts
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {S : List G} {test : G → Bool} {member : G → List G → Bool}

variable (D : Board G) (U : List D.X) (points : ∀ x, x ∈ U)

def fits (g : G) : Bool :=
  U.all fun x => D.source x == D.target (g • x)

include points in
theorem fits_iff (g : G) : fits D U g = true ↔ D.Match g := by
  simp only [fits,Board.Match,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h x => h x (points x),fun h x _ => h x⟩

def candidates (S : List G) : List (State G) :=
  (S.filter (fits D U)).map fun g => some (g,[])

include points in
theorem candidate_iff (all : ∀ g : G, g ∈ S) (g : G) :
    D.Match g ↔ ∃ t ∈ candidates D U S, (reply t).denotes g := by
  constructor
  · intro m
    exact ⟨_,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨all g,(fits_iff D U points g).mpr m⟩,rfl⟩,
      mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩⟩
  rintro ⟨t,a,q⟩
  obtain ⟨x,n,rfl⟩ := List.mem_map.mp a
  have e : x⁻¹*g ∈ groupOf ([] : List G) := q
  rw [groupOf,show {x : G | x ∈ ([] : List G)} = ∅ from by simp,
    Subgroup.closure_empty,Subgroup.mem_bot,inv_mul_eq_one] at e
  exact e ▸ (fits_iff D U points x).mp (List.mem_filter.mp n).2

def scan (S : List G) (all : ∀ g, g ∈ S) : D.Answer :=
  ⟨Records.join (candidates D U S),Records.union_correct
    (ScalarOrbit.goal G D.source D.target) _ (candidate_iff D U points all)⟩

end QIso.Isolation

