import Quasigroup.NumberTuples

/-! Enumerate the images of a short basis. Test both the rank lower bound and coverage of the entire target list using its coefficient space. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}
variable [DecidableEq K] {xs : List X}

def passes (K : Type w) [Field K] [Fintype K] [DecidableEq K] [Module K Y]
    (R : ℕ) (S : Finset (X →+ Y)) (C : Fin n → X →+ Y) :=
  decide ((∀ c : Fin n → K, c ≠ 0 → R < (univ.image (⇑(mix C c))).card) ∧
    ∀ L ∈ S, ∃ c : Fin n → K, L = mix C c)

def bases (K : Type w) [Field K] [Fintype K] [DecidableEq K] [Module K Y]
    (R : ℕ) (S : Finset (X →+ Y)) (n : ℕ) :=
  (tuples S n).filter fun C => passes K R S C = true

theorem bases_iff {S : Finset (X →+ Y)} :
    B ∈ bases K R S n ↔ (∀ i, B i ∈ S) ∧ Strong K B R ∧ ∀ L ∈ S, ∃ c, L = combo K B c := by
  rw [bases,mem_filter,tuples,Fintype.mem_piFinset]
  simp only [passes,decide_eq_true_eq,mix_eq,weight,Strong]

theorem bases_count (S : Finset (X →+ Y)) (R n : ℕ) :
    (bases K R S n).card ≤ S.card^n := (card_filter_le _ _).trans_eq (tuple_count _ _)

def labels (K : Type w) [Field K] [Fintype K] [Module K Y]
    (B : Fin n → X →+ Y) (F : Finset (X →+ Y)) :=
  univ.filter fun c : Fin n → K => mix B c ∈ F

omit [DecidableEq K] in
theorem names {F : Finset (X →+ Y)} (c : Fin n → K) :
    c ∈ labels K B F ↔ combo K B c ∈ F := by
  rw [labels,mem_filter,mix_eq]
  exact and_iff_right (mem_univ _)

omit [DecidableEq K] in
theorem decode {F S : Finset (X →+ Y)}
    (cover : ∀ L ∈ S, ∃ c, L = combo K B c) (inc : F ⊆ S) :
    (labels K B F).image (mix B) = F := by
  ext L
  rw [mem_image]
  constructor
  · rintro ⟨c,h,rfl⟩
    rw [mix_eq]
    exact (names c).mp h
  intro h
  obtain ⟨c,rfl⟩ := cover _ (inc h)
  exact ⟨c,(names c).mpr h,mix_eq _ _⟩

end QIso.Numbering

