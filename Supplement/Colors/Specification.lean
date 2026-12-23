import Supplement.Colors.Ranks

/-!
# Reading a ranked answer in terms of the original tables

The coset, generator assertion and membership test below use the original
tables, without reference to their ranks. The table index can be empty.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue
universe u v
variable {A : Type} [Fintype A] {N k : ℕ} {I : Type u} (r : I → ℕ) {C : I → Type v}
  (f h : Tables A r C)

def sourceRanks (k : ℕ) := left (pack r k f) (pack r k h)
def targetRanks (k : ℕ) := right (pack r k f) (pack r k h)

def MatchesAll (g : Perm A) : Prop := ∀ i x, f i x = h i (g ∘ x)

def group (f : Tables A r C) : Subgroup (Perm A) where
  carrier := {g | MatchesAll r f f g}
  one_mem' _ _ := rfl
  mul_mem' {g h} a b i x := (b i x).trans (a i (h ∘ x))
  inv_mem' {g} a i x := by
    have e : g ∘ (g.symm ∘ x) = x := funext fun j => g.apply_symm_apply (x j)
    exact (congrArg (f i) e.symm).trans (a i (g.symm ∘ x)).symm

theorem matches_ranks (b : ∀ i, r i ≤ k) (g : Perm A) :
    Preserves (sourceRanks r f h k) (targetRanks r f h k) g ↔ MatchesAll r f h g :=
  (preserves_rank _ _ g).trans (preserves_pack r b f h g)

theorem group_ranks (b : ∀ i, r i ≤ k) :
    stabilizer (Perm A) (sourceRanks r f h k) = group r f := by
  rw [sourceRanks,stabilizer_rank]
  ext g
  exact preserves_pack r b f f g

variable (F : Goal (Perm A)) (e : A ≃ Fin N)
  (s : State (Perm A)) (length : ℕ)

def Specification : Prop :=
  (s = none ↔ ¬ ∃ g, F.accepts g ∧ MatchesAll r f h g) ∧
  (∀ a L, s = some (a,L) →
    (F.accepts a ∧ MatchesAll r f h a) ∧
    groupOf L = F.source ⊓ group r f ∧
    (∀ g, g ∈ coset a (groupOf L) ↔ F.accepts g ∧ MatchesAll r f h g) ∧
    L.length ≤ length) ∧
  (∀ g, Sims.Cache.accepts e s g = true ↔ F.accepts g ∧ MatchesAll r f h g)

theorem specification (b : ∀ i, r i ≤ k)
    (ok : (restrict F (sourceRanks r f h k) (targetRanks r f h k)).Matches s)
    (short : ∀ a L, s = some (a,L) → L.length ≤ length) :
    Specification r f h F e s length := by
  have p : ∀ g, (reply s).denotes g ↔ F.accepts g ∧ MatchesAll r f h g := fun g =>
    (Schreier.finish ok g).symm.trans (and_congr Iff.rfl (matches_ranks r f h b g))
  refine ⟨(rejects ok).trans (not_congr (exists_congr fun g =>
    and_congr Iff.rfl (matches_ranks r f h b g))),?_,fun g =>
      (Sims.Cache.accepts_iff e s g).trans (p g)⟩
  intro a L t
  rw [t] at ok p
  refine ⟨⟨ok.1.1,(matches_ranks r f h b a).mp ok.1.2⟩,?_,p,short a L t⟩
  exact ok.2.trans (congrArg (F.source ⊓ ·) (group_ranks r f h b))

end QIso.Supplement.Colors
