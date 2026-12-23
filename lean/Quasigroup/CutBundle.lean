import Quasigroup.CutScan

/-! Group together every row with the same inverse image of the center. The new map has exactly the old central preimage, while seeing all central coordinates in its class. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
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

abbrev ClassOf (i : I) := {j : I // scalar π j = scalar π i}

def tuple (i : I) := pack (fun j : ClassOf π i => π j.val)

abbrev Bundle (i : I) := (tuple π i).range

def bundled (i : I) : G →* Bundle π i := (tuple π i).rangeRestrict

theorem total_bundle (i : I) : Function.Surjective (bundled π i) :=
  (tuple π i).rangeRestrict_surjective

def evaluate (i j : I) (a : scalar π j = scalar π i) : Bundle π i →* X j where
  toFun x := x.val ⟨j,a⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem value (i j : I) (a : scalar π j = scalar π i) (g : G) :
    evaluate π i j a (bundled π i g) = π j g := rfl

include onto in
theorem evaluate_full (i j : I) (a : scalar π j = scalar π i) :
    Function.Surjective (evaluate π i j a) := by
  intro x
  obtain ⟨g,rfl⟩ := onto j x
  exact ⟨bundled π i g,rfl⟩

include onto in
theorem bundled_key (i : I) : scalar (bundled π) i = scalar π i := by
  ext x
  rw [commuting _ (total_bundle π)]
  constructor
  · intro h
    rw [commuting π onto]
    exact fun g => congrArg (fun t : Bundle π i => t.val ⟨i,rfl⟩) (h g)
  intro h g
  apply Subtype.ext
  funext j
  exact (commuting π onto j.val x).mp (j.property.symm ▸ h) g

include onto in
theorem evaluation_center (i j : I) (a : scalar π j = scalar π i) :
    (center (X j)).comap (evaluate π i j a) = center (Bundle π i) := by
  ext y
  obtain ⟨g,rfl⟩ := total_bundle π i y
  change g ∈ scalar π j ↔ g ∈ scalar (bundled π) i
  rw [bundled_key π onto,a]

end QIso.Cut

