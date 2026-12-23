import Supplement.Cayley.Generators
import Supplement.Colors.Specification

/-!
# Transporting colors through the Cayley labels

A family uses the same list of arities on both carriers. The arities,
index type and color spaces are independent of the chosen numberings.
-/
set_option autoImplicit false
namespace QIso.Supplement.Cayley
open Equiv Short Colors
universe u v w t
variable {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
  (e : G ≃ Fin n) (d : H ≃ Fin n) {I : Type w} (r : I → ℕ) {C : I → Type t}

abbrev Data (A : Type u) (r : I → ℕ) (C : I → Type t) :=
  ∀ i, (Fin (r i) → A) → C i

variable (f : Data G r C) (h : Data H r C)

def relabel {A : Type u} (j : A ≃ Fin n) (r : I → ℕ) (c : Data A r C) :
    Tables (Fin n) r C := fun i x => c i (j.symm ∘ x)

def Agree (g : G ≃* H) : Prop := ∀ i x, f i x = h i (g ∘ x)

def fixing : Subgroup (MulAut G) where
  carrier := {g | Agree r f f g}
  one_mem' _ _ := rfl
  mul_mem' {a b} s t i x := (t i x).trans (s i (b ∘ x))
  inv_mem' {a} s i x := by
    have z : a ∘ (a.symm ∘ x) = x := funext fun j => a.apply_symm_apply (x j)
    exact (congrArg (f i) z.symm).trans (s i (a.symm ∘ x)).symm

theorem agree_iff (g : G ≃* H) :
    MatchesAll r (relabel e r f) (relabel d r h) (encode e d g) ↔ Agree r f h g := by
  constructor
  · intro a i x
    simpa [relabel,Function.comp_def,encode] using a i (e ∘ x)
  intro a i x
  simpa [relabel,Function.comp_def,encode] using a i (e.symm ∘ x)

theorem decode_iff (g : Perm (Fin n)) (ok : (table e).Iso (table d) g) :
    MatchesAll r (relabel e r f) (relabel d r h) g ↔ Agree r f h (decode e d g ok) := by
  rw [←agree_iff e d,encode_decode]

theorem exists_colored_iff :
    (∃ g, (table e).Iso (table d) g ∧ MatchesAll r (relabel e r f) (relabel d r h) g) ↔
      ∃ a, Agree r f h a := by
  constructor
  · rintro ⟨g,t,s⟩
    exact ⟨_,(decode_iff e d r f h g t).mp s⟩
  rintro ⟨g,t⟩
  exact ⟨_,encode_iso e d g,(agree_iff e d r f h g).mpr t⟩

theorem generated_colored (L : List (Perm (Fin n)))
    (t : groupOf L = (table e).aut ⊓ Colors.group r (relabel e r f)) :
    groupOf (generators e L (t.le.trans inf_le_left)) = fixing r f := by
  rw [generated,t]
  ext a
  change (table e).Iso (table e) (encode e e a) ∧
    MatchesAll r (relabel e r f) (relabel e r f) (encode e e a) ↔ Agree r f f a
  exact ⟨fun h => (agree_iff e e r f f a).mp h.2,
    fun h => ⟨encode_iso e e a,(agree_iff e e r f f a).mpr h⟩⟩

end QIso.Supplement.Cayley
