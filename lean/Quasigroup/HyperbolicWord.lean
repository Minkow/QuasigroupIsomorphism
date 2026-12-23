import Quasigroup.ParaShape

/-! Short words in a set of moves. Length is an upper bound and the order in products is the left action convention. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
universe u v w z
variable {G : Type w} [Group G] {R : Set G} {n m : ℕ} {g h : G}

def Short (R : Set G) (n : ℕ) (g : G) : Prop :=
  ∃ L : List G, (∀ r ∈ L, r ∈ R) ∧ L.length ≤ n ∧ L.prod = g

theorem Short.one : Short R 0 1 := ⟨[],by simp⟩

theorem Short.step (r : g ∈ R) : Short R 1 g := ⟨[g],by simp [r]⟩

theorem Short.up (h : Short R n g) (le : n ≤ m) : Short R m g := by
  obtain ⟨L,a,b,c⟩ := h
  exact ⟨L,a,b.trans le,c⟩

theorem Short.mul (a : Short R n g) (b : Short R m h) : Short R (n+m) (g*h) := by
  obtain ⟨L,a,b',rfl⟩ := a
  obtain ⟨M,c,d,rfl⟩ := b
  refine ⟨L++M,fun r e => ?_,by rw [List.length_append]; omega,List.prod_append⟩
  exact (List.mem_append.mp e).elim (a r) (c r)

theorem Short.inv (a : Short R n g) (stable : ∀ g ∈ R, g⁻¹ ∈ R) : Short R n g⁻¹ := by
  obtain ⟨L,a,b,rfl⟩ := a
  refine ⟨(L.map (·⁻¹)).reverse,fun r e => ?_,by simpa,?_⟩
  · obtain ⟨r,t,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp e)
    exact stable r (a r t)
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons,List.reverse_cons,List.prod_append,List.prod_nil,mul_one,
      List.prod_cons,mul_inv_rev]
    rw [ih (fun x hx => a x (List.mem_cons_of_mem _ hx)) (by simp only [List.length_cons] at b; omega)]

theorem Short.inside (a : Short R n g) : g ∈ Subgroup.closure R := by
  obtain ⟨L,a,_,rfl⟩ := a
  exact (Subgroup.closure R).list_prod_mem fun r h => Subgroup.subset_closure (a r h)

end QIso.Hyperbolic

