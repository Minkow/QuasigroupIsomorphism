import Quasigroup.MedianWeight

/-! Enumerate a neighborhood in a specified order, then obtain the greatest optimum on the full subgroup lattice. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}
variable {I : Type v} {F : Finset I} {T : I → Finset G} {S : I → AddSubgroup G}

def chosen (F : Finset I) (T : I → Finset G) (D : Finset (List G)) :=
  D.filter fun l => ∀ m ∈ D, noWorse F T l m = true

def select (F : Finset I) (T : I → Finset G) (xs : List G) (P : Finset G) (k : ℕ) :=
  (chosen F T (descriptions xs P k)).biUnion hull

theorem chosen_iff (h : ∀ i ∈ F, Names (T i) (S i))
    (xs : List G) (P : Finset G) (k : ℕ) (l : List G) :
    l ∈ chosen F T (descriptions xs P k) ↔
      l ∈ descriptions xs P k ∧ Wins F S (pool xs P k) (gen l) := by
  classical
  rw [chosen,mem_filter]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨u,mem_image_of_mem _ u,?_⟩
    intro W e
    obtain ⟨m,hm,rfl⟩ := mem_image.mp e
    exact (compare_exact h _ _).mp (v m hm)
  exact fun ⟨u,_,a⟩ => ⟨u,fun m v =>
    (compare_exact h _ _).mpr (a _ (mem_image_of_mem _ v))⟩

theorem exact_center {K : ℕ} (full : ∀ x, x ∈ xs) (rep : Names P V)
    (tables : ∀ i ∈ F, Names (T i) (S i)) (nonempty : F.Nonempty)
    (near : ∀ i ∈ F, gap V (S i) ≤ K) (fuel : K^2 < 2^k) :
    Names (select F T xs P k) (center F S) := by
  classical
  have a := contains full rep fuel
  intro x
  rw [select,mem_biUnion]
  constructor
  · rintro ⟨l,h,e⟩
    have w := ((chosen_iff tables _ _ _ l).mp h).2
    rw [hull_iff,(local_wins nonempty near a).mp w] at e
    exact e
  intro m
  obtain ⟨l,h,e⟩ := ball full rep ((close nonempty near (canonical F S).1).trans_lt fuel)
  exact ⟨l,(chosen_iff tables _ _ _ l).mpr ⟨h,(local_wins nonempty near a).mpr e⟩,
    (hull_iff _ _).mpr (by rwa [e])⟩

end QIso.Median

