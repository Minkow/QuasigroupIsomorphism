import Quasigroup.CutBundleCheck

/-! Search for the least kernel in each class. A missed class keeps its old representative for access to the simultaneous image. -/
set_option autoImplicit false
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

open Short
variable (L : List G) (K : I → List G) [∀ i, DecidableEq (X i)]
  (gen : groupOf L = ⊤) (ker : ∀ i, groupOf (K i) = (π i).ker)
  {s r : List I} (all : ∀ i, i ∈ s)

def want (s : List I) (j i : I) : Bool := test π L K j i && fits π L K s i

def better (s : List I) (j : I) : I :=
  (s.find? (want π L K s j)).getD j

def improve (s : List I) := (scan π L K s).map (better π L K s)

def succeeds (s : List I) := (improve π L K s).all (fits π L K s)

include q onto gen ker all

theorem want_iff {j : I} (a : scalar π j ≠ ⊤) (i : I) :
    want π L K s j i = true ↔ scalar π j = scalar π i ∧ Least π i := by
  rw [want,Bool.and_eq_true,test_iff π q onto L K gen ker a]
  exact and_congr_right fun k => fits_iff π q onto L K gen ker all (k ▸ a)

theorem same_key {j : I} (a : scalar π j ≠ ⊤) :
    scalar π j = scalar π (better π L K s j) := by
  unfold better
  cases h : s.find? (want π L K s j) with
  | none => rfl
  | some i => exact ((want_iff π q onto L K gen ker all a i).mp (List.find?_some h)).1

theorem found_least {j i : I} (a : scalar π j ≠ ⊤)
    (m : scalar π j = scalar π i) (k : Least π i) :
    Least π (better π L K s j) := by
  unfold better
  cases h : s.find? (want π L K s j) with
  | none =>
    exact (List.find?_eq_none.mp h i (all i)
      ((want_iff π q onto L K gen ker all a i).mpr ⟨m,k⟩)).elim
  | some t => exact ((want_iff π q onto L K gen ker all a t).mp (List.find?_some h)).2

end QIso.Cut

