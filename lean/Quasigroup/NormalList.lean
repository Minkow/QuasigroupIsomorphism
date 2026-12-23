import Quasigroup.OrbitList
import Mathlib.GroupTheory.Commutator.Basic

/-! Generate a normal closure from actual lists. Use a missing
conjugate as the next generator. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def sweep (S T : List G) :=
  (letters S).flatMap fun x => T.map fun y => x*y*x⁻¹

def missing (member : G → List G → Bool) (S T : List G) :=
  (sweep S T).find? (fun g => !(member g T))

def extend (member : G → List G → Bool) (S : List G) : ℕ → List G → List G
  | 0,T => T
  | n+1,T =>
    match missing member S T with
    | none => T
    | some g => extend member S n (g::T)

def compute (member : G → List G → Bool) (S U : List G) (b : ℕ) :=
  extend member S b (select member U)

theorem candidates (S T : List G) :
    (sweep S T).length = 2*S.length*T.length := by
  simp [sweep,List.length_flatMap,letters,List.sum_replicate,two_mul,Function.comp_def,Nat.add_mul]

theorem preserved {H : Subgroup G} [H.Normal] (le : groupOf T ≤ H)
    {g : G} (h : g ∈ sweep S T) : g ∈ H := by
  obtain ⟨x,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  exact (inferInstance : H.Normal).conj_mem y (le (subset_closure hy)) x

include ok

theorem finished (gen : groupOf S = ⊤) (h : missing member S T = none) :
    (groupOf T).Normal := by
  have step (x) (a : x ∈ letters S) (y) (b : y ∈ groupOf T) : x*y*x⁻¹ ∈ groupOf T := by
    let f := (MulAut.conj x).toMonoidHom
    have u : groupOf T ≤ (groupOf T).comap f := by
      refine (Subgroup.closure_le _).mpr ?_
      intro z m
      have k := List.find?_eq_none.mp h (x*z*x⁻¹)
        (List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨z,m,rfl⟩⟩)
      exact (ok _ _).mp (by simpa using k)
    exact u b
  apply normalizer_eq_top_iff.mp
  apply top_unique
  rw [←gen]
  apply (Subgroup.closure_le _).mpr
  intro x m
  apply mem_normalizer_iff.mpr
  intro y
  refine ⟨step x (List.mem_append_left _ m) y,fun k => ?_⟩
  have v := step x⁻¹ (List.mem_append_right _ (List.mem_map_of_mem m)) _ k
  simpa [mul_assoc] using v

theorem new_element {g : G} (h : missing member S T = some g) : g ∉ groupOf T := by
  have k := List.find?_some h
  exact mt (ok g T).mpr (by simpa using k)

end QIso.NormalList
