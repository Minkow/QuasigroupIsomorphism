import Quasigroup.OrbitList

/-! No unchecked fuel cutoff. At each nonterminal step the new
representative occupies a previously unseen coset. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v
variable {G : Type u} [Group G]

structure Frame (S : List G) (K : Subgroup G) (T : List G) : Prop where
  one : 1 ∈ T
  inside : ∀ x ∈ T, x ∈ groupOf S
  unique : T.Pairwise (fun x t => t⁻¹*x ∉ K)

variable {S T : List G} {K : Subgroup G} {test : G → Bool}
    (ok : ∀ g, test g = true ↔ g ∈ K)
include ok

theorem append {x : G} (h : Frame S K T) (e : next test S T = some x) :
    Frame S K (x::T) := by
  have xx := List.mem_of_find?_eq_some e
  have cond := List.find?_some e
  simp only [Bool.not_eq_true',List.any_eq_false,ok] at cond
  refine ⟨List.mem_cons_of_mem _ h.one,?_,List.pairwise_cons.mpr ⟨cond,h.unique⟩⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · obtain ⟨s,hs,t,ht,rfl⟩ := (edge _).mp xx
    exact (groupOf S).mul_mem (letters_mem hs) (h.inside _ ht)
  exact h.inside _ hy

theorem complete {b : ℕ} (limit : Small (groupOf S) K b) (n : ℕ) (h : Frame S K T)
    (le : b ≤ n+T.length) :
    Frame S K (grow test S n T) ∧ next test S (grow test S n T) = none := by
  induction n generalizing T with
  | zero =>
    rw [grow]
    refine ⟨h,?_⟩
    cases e : next test S T with
    | none => rfl
    | some x =>
      have j := append ok h e
      have k := limit _ j.inside j.unique
      simp only [List.length_cons] at k
      omega
  | succ n ih =>
    rw [grow]
    cases e : next test S T with
    | none => exact ⟨h,e⟩
    | some x => exact ih (append ok h e) (by rw [List.length_cons]; omega)

theorem closed {b : ℕ} (limit : Small (groupOf S) K b) :
    Frame S K (tour test S b) ∧ next test S (tour test S b) = none :=
  complete ok limit b (T := [1]) ⟨by simp,by simp,by simp⟩ (Nat.le_add_right _ _)

theorem pick_mem (done : next test S T = none) {x : G} (hx : x ∈ edges S T) :
    pick test T x ∈ T ∧ (pick test T x)⁻¹*x ∈ K := by
  have h := List.find?_eq_none.mp done x hx
  simp only [Bool.not_eq_true',Bool.not_eq_false] at h
  unfold pick
  cases e : T.find? (fun t => test (t⁻¹*x)) with
  | some y =>
    have k := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e,(ok _).mp k⟩
  | none =>
    obtain ⟨t,ht,k⟩ := List.any_eq_true.mp h
    exact (List.find?_eq_none.mp e t ht k).elim

end QIso.Schreier
