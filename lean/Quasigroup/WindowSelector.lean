import Quasigroup.WindowTrim

/-!
# The greatest minimizer for local observations

The feasible family, pairwise sums and length restoration are obtained
from the bounded observation rules. No common ambient space of values
is part of the input.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] {W : Window G} {X : Ω → G}
  {r p : ℕ} {C D : Set G} [Fintype Ω] [Nonempty Ω]

theorem length.submod (hc : W.length r C) (hd : W.length r D) (h : W.Fits X 1)
    (large : 6 ≤ r) (room : 4*r ≤ W.radius) :
    W.price X (C ∩ D) + W.price X (W.sumCode r C D) ≤ W.price X C + W.price X D := by
  let μ := Law.uniform Ω
  let J := W.sumCode r C D
  let f := W.blockOf X
  have rel := hc.rel h (by omega) (by omega)
  have rel' := hd.rel h (by omega) (by omega)
  have ri := (hc.inter hd (by omega)).rel h (by omega) (by omega)
  have rj := (hc.sum hd (by omega)).rel h (by omega) (by omega)
  have he : μ.ent (f (C ∩ D)) = μ.joint (f C) (f D) := by
    apply μ.change
    intro x y
    exact (ri x y).trans ((and_congr (rel x y).symm (rel' x y).symm).trans
      (Iff.of_eq (Prod.mk.injEq _ _ _ _).symm))
  have ht : μ.joint (f C) (f D) + μ.ent (f J) ≤ μ.ent (f C) + μ.ent (f D) :=
    μ.submod (fun a b e => (rj a b).mpr ((hc.contains hd).1 ((rel a b).mp e)))
      (fun a b e => (rj a b).mpr ((hc.contains hd).2 ((rel' a b).mp e)))
  rw [← he] at ht
  unfold price
  unfold f μ J at ht
  linarith [hc.order hd (by omega)]

variable [Fintype G]

/-- Data needed for selection. The comparison witness is supplied by
the local sampling and lifting theorem in §6. -/
structure Selection (W : Window G) (X : Ω → G) (r : ℕ) : Prop where
  letters : W.Letters X
  neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a)
  large : 6 ≤ r
  room : 4*r ≤ W.radius
  comparison : ∃ C, W.length r C ∧ W.price X C ≤ 5*(r:ℝ)/32

omit [Fintype G] in
def Minimizes (W : Window G) (X : Ω → G) (r : ℕ) (C : Set G) :=
  W.length r C ∧ ∀ D, W.length r D → W.price X C ≤ W.price X D

omit [Fintype G] in
def Canonical (W : Window G) (X : Ω → G) (r : ℕ) (C : Set G) :=
  W.Minimizes X r C ∧ ∀ D, W.Minimizes X r D → D ⊆ C

namespace Selection
variable (A : W.Selection X r)

def candidates (W : Window G) (r : ℕ) := univ.filter (W.length r)

theorem mem (W : Window G) (r : ℕ) (C : Set G) :
    C ∈ candidates W r ↔ W.length r C := by simp [candidates]

def region : Region (Set G) where
  feasible := candidates W r
  score := W.price X
  size := Set.ncard
  strict := Set.ncard_strictMono
  meet := (· ∩ ·)
  join := W.sumCode r
  threshold := 5*(r:ℝ)/32
  good := by
    obtain ⟨C,hc,he⟩ := A.comparison
    exact ⟨C,(mem W r C).mpr hc,he⟩
  inter := by
    simp only [mem]
    have := A.room
    exact fun _ hc _ hd => hc.inter hd (by omega)
  left := by
    simp only [mem]
    exact fun _ hc _ hd => (hc.contains hd).1
  right := by
    simp only [mem]
    exact fun _ hc _ hd => (hc.contains hd).2
  submod := by
    simp only [mem]
    exact fun _ hc _ hd => hc.submod hd A.letters.short A.large A.room
  shorten := by
    simp only [mem]
    have := A.room
    have := A.large
    exact fun _ hc _ hd lo => (hc.sum hd (by omega)).shorten A.letters
      (by omega) (by omega) (by omega) A.large lo

theorem best (C : Set G) : A.region.Best C ↔ W.Minimizes X r C := by
  simp only [Region.Best,region,mem,Minimizes]

theorem greatest (C : Set G) : A.region.Greatest C ↔ W.Canonical X r C := by
  simp only [Region.Greatest,A.best,Canonical]
  rfl

include A in
theorem unique : ∃! C, W.Canonical X r C := by
  simp only [← A.greatest]
  exact A.region.unique

include A in
omit [Fintype G] in
theorem optimal_generated [AddCommGroup V] [Finite V] (S : W.Space V r)
    (opt : W.Minimizes X r S.code) : S.Generated X := by
  have := A.room
  have := A.large
  have ht := S.trimmed_price A.letters.short (by omega) (by omega)
  have h := opt.2 _ ⟨_,_,inferInstance,S.restrict (S.trim X),rfl⟩
  rw [S.price_eq A.letters.short (by omega) (by omega),
    Space.price_eq _ A.letters.short (by omega) (by omega)] at h
  exact ht.2 (le_antisymm ht.1 h)

include A in
omit [Fintype G] in
theorem low (opt : W.Minimizes X r C) : W.price X C ≤ 5*(r:ℝ)/32 := by
  obtain ⟨D,hd,lo⟩ := A.comparison
  exact (opt.2 _ hd).trans lo

end Selection

variable [Fact p.Prime]

theorem selection (hP : ∀ x : G, p • x = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 4*limit p (W.deficit X) ≤ W.radius) :
    W.Selection X (limit p (W.deficit X)) := by
  have hl := limit_lb (Fact.out (p := p.Prime)).two_le (W.deficit X)
  obtain ⟨V,g,f,S,_,_,le,_⟩ := reference hP h neg (by omega)
  refine ⟨h,neg,hl,room,S.code,⟨V,g,f,S,rfl⟩,?_⟩
  rwa [S.price_eq h.short (by omega) (by omega)]

theorem canonical (hP : ∀ x : G, p • x = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 4*limit p (W.deficit X) ≤ W.radius) :
    (∃! C, W.Canonical X (limit p (W.deficit X)) C) ∧
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V)
      (S : W.Space V (limit p (W.deficit X))),
      W.Canonical X (limit p (W.deficit X)) S.code ∧
      (∀ v : V, p • v = 0) ∧ S.Generated X ∧
      S.objective X ≤ 5*(limit p (W.deficit X):ℝ)/32 ∧
      |logOrder V - Real.logb 2 (Fintype.card Ω)| ≤ S.objective X ∧
      logValues (S.label ∘ X) ≤ S.objective X + W.deficit X := by
  have A := selection hP h neg room
  refine ⟨A.unique,?_⟩
  obtain ⟨C,hc,_⟩ := A.unique
  obtain ⟨V,g,f,S,rfl⟩ := hc.1.1
  have lo := A.low hc.1
  have := A.large
  rw [S.price_eq h.short (by omega) (by omega)] at lo
  exact ⟨V,g,f,S,hc,S.exponent hP (by omega),A.optimal_generated S hc.1,
    lo,S.bounds h neg (by omega) (by omega)⟩

end QIso.Entropy.Window
