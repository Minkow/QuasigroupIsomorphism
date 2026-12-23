import Quasigroup.MedianPlans

/-! Compute a minimum once, then take the union of all minimizing tables. This equals the greatest minimizer because that table occurs among the trials. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {U V : AddSubgroup G} {P : Finset G} {k : ℕ} {xs : List G}
variable {I : Type v} {F : Finset I} {T : I → Finset G} {S : I → AddSubgroup G}

def unionBest (F : Finset I) (T : I → Finset G) (D : Finset (List G)) : Finset G :=
  if h : D.Nonempty then
    let low := D.inf' h (weight F T)
    (D.filter fun l => weight F T l = low).biUnion hull
  else ∅

def quick (F : Finset I) (T : I → Finset G) (xs : List G) (P : Finset G) (k : ℕ) :=
  unionBest F T (plans xs P k)

theorem union_exact {D : Finset (List G)} (tables : ∀ i ∈ F, Names (T i) (S i))
    (h : ∃ l ∈ D, gen l = center F S) : Names (unionBest F T D) (center F S) := by
  obtain ⟨l,m,e⟩ := h
  have hn : D.Nonempty := ⟨l,m⟩
  have g := canonical F S
  have val : weight F T l = D.inf' hn (weight F T) := by
    refine le_antisymm (le_inf' hn _ ?_) (inf'_le _ m)
    intro t _
    rw [weight_exact tables,weight_exact tables,e]
    exact g.1 _
  intro x
  rw [unionBest,dif_pos hn]
  simp only [mem_biUnion,mem_filter,hull_iff,← val]
  constructor
  · rintro ⟨t,⟨_,eq⟩,r⟩
    rw [weight_exact tables,weight_exact tables,e] at eq
    exact g.2 _ (fun V => eq.trans_le (g.1 V)) r
  intro a
  exact ⟨l,⟨m,rfl⟩,by rwa [e]⟩

theorem quick_exact {K : ℕ} (full : ∀ x, x ∈ xs) (rep : Names P V)
    (tables : ∀ i ∈ F, Names (T i) (S i)) (nonempty : F.Nonempty)
    (near : ∀ i ∈ F, gap V (S i) ≤ K) (fuel : K^2 < 2^k) :
    Names (quick F T xs P k) (center F S) :=
  union_exact tables (covers_ball full rep ((close nonempty near (canonical F S).1).trans_lt fuel))

end QIso.Median

