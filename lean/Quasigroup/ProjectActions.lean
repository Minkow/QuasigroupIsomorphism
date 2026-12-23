import Quasigroup.AdaptiveDepth

/-! Evaluate both terminal actions using the strong generating table
of the stable derived subgroup, even when there is no section as groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

open Shifts Short
variable {C : Type u} [Group C] {π : G →* C} {b t d : ℕ} {A : Finset ℕ}
  [Finite G] {X : Type v} {Y : Type w} [Finite X] [Finite Y]
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  {U : List X} {V : List Y} {m : ℕ}
  (sizeC : Nat.card X ≤ m) (sizeG : Nat.card Y ≤ d)
  (baseC : Sims.Base (⊤ : Subgroup C) U) (baseG : Sims.Base (⊤ : Subgroup G) V)
  {S : List G} (gen : groupOf S = ⊤) (room : Nat.card G < 2^(b+1))
  (cap : Cap A d) (e : Endpoint π b t A)

def lift (π : G →* C) (U : List X) (V : List Y) (m d b : ℕ) (S : List G) :=
  (Sims.lifter π U V (m+d) (NormalList.fast (Sims.member V d) S b)).back

def rest (π : G →* C) (U : List X) (V : List Y) (m d b : ℕ) (S : List G) (g : G) :=
  g / lift π U V m d b S (π g)

include sizeC sizeG baseC baseG gen room e

theorem pure (c : C) :
    paired π (finalPart G b) (lift π U V m d b S c) = (1,c) := by
  let T := NormalList.fast (Sims.member V d) S b
  have j := (Sims.lifter_exact π U V (Nat.add_le_add sizeC sizeG) baseC baseG T).lift c
  have eq : groupOf T = finalPart G b :=
    NormalList.fast_correct (Sims.decides sizeG baseG) room gen
  rw [eq,e.full] at j
  exact Prod.ext ((QuotientGroup.eq_one_iff _).mpr (j (mem_top _)).1) (j (mem_top _)).2

theorem residual (g : G) :
    paired π (finalPart G b) (rest π U V m d b S g) =
      (QuotientGroup.mk' (finalPart G b) g,1) := by
  rw [rest,map_div,pure sizeC sizeG baseC baseG gen room e]
  change (QuotientGroup.mk' (finalPart G b) g,π g)/(1,π g) = _
  simp

theorem actions {a : Board G} (fix : a.Fixed (removed π b)) (c : C) (g : G) :
    let ρ := (Board.descends (paired π (finalPart G b)) (onto π _ e.full) (kernel π _).le fix).choose
    ρ (1,c) = MulAction.toPermHom G a.X (lift π U V m d b S c) ∧
    ρ (QuotientGroup.mk' (finalPart G b) g,1) = MulAction.toPermHom G a.X (rest π U V m d b S g) := by
  intro ρ
  have h := (Board.descends (paired π (finalPart G b)) (onto π _ e.full) (kernel π _).le fix).choose_spec
  constructor
  · exact (congrArg ρ (pure sizeC sizeG baseC baseG gen room e c).symm).trans (h _)
  exact (congrArg ρ (residual sizeC sizeG baseC baseG gen room e g).symm).trans (h _)

end QIso.Separation
