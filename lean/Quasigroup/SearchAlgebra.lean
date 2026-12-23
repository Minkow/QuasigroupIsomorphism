import Quasigroup.SearchRestart

/-! Generate the commutative operator ring from the stored list
and its inverses. The abelian subgroup can still be too large to enumerate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

def matrices (ρ : Rep G M) (V : List J) :=
  (letters V).map (fun x => act ρ (s.proj x))

theorem matrices_count (ρ : Rep G M) (V : List J) :
    (s.matrices ρ V).length = 2*V.length := by
  simp [matrices,letters,two_mul]

theorem matrices_generate (ρ : Rep G M) (V : List J) :
    Subring.closure {g | g ∈ s.matrices ρ V} = Linear.ring ρ (s.image V) := by
  let D := Subring.closure {g | g ∈ s.matrices ρ V}
  have atom (g : J) (m : g ∈ letters V) : act ρ (s.proj g) ∈ D :=
    Subring.subset_closure (List.mem_map.mpr ⟨g,m,rfl⟩)
  apply le_antisymm
  · apply Subring.closure_le.mpr
    intro f h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp (show f ∈ s.matrices ρ V from h)
    exact generator (Subgroup.mem_map_of_mem s.proj (letters_mem m))
  apply Subring.closure_le.mpr
  rintro _ ⟨_,⟨x,h,rfl⟩,rfl⟩
  change act ρ (s.proj x) ∈ D
  induction h using Subgroup.closure_induction_left with
  | one => rw [map_one,map_one]; exact D.one_mem
  | mul_left g m _ _ ih =>
    rw [map_mul,map_mul]
    exact D.mul_mem (atom g (List.mem_append_left _ m)) ih
  | inv_mul_cancel g m _ _ ih =>
    rw [map_mul,map_mul]
    exact D.mul_mem (atom g⁻¹ (List.mem_append_right _ (List.mem_map.mpr ⟨g,m,rfl⟩))) ih

end Source

variable [Finite M] [Nontrivial M]

inductive Answer (ρ : Rep G M) (N a : ℕ)
  | cut (U : AddSubgroup M) (keep : Linear.Invariant ρ U)
  | blocks (U : AddSubgroup M) (sum : OrbitSum ρ U)
  | small (bound : Nat.card G ≤ (a*a)^10*N)

def answer_of_atom {D : Subring (AddMonoid.End M)} {U : AddSubgroup M}
    (atom : Linear.Atom D U) (comm : Commutative D) (ok : Normalizes ρ D)
    (all : ∀ f, Intertwines ρ f → Central D f) : Answer ρ N a := by
  have good := Family.good atom ok
  by_cases h : (assemble ρ U).range = ⊤
  · exact .blocks U ⟨atom.pos,atom.strict,Family.block atom ok all,
      total_injective comm good Subtype.val_injective,fun x =>
        (show x ∈ (assemble ρ U).range by rw [h]; trivial)⟩
  exact .cut _ ⟨positive good,h,Family.stable,Family.preserved atom ok all⟩

end QIso.Soluble.Search
