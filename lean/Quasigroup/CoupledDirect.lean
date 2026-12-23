import Quasigroup.CoupledTransport

/-! Instantiate membership and lifting from two explicit bases.
This leaves just the second-factor solver. A reference solver
for arbitrary second factors is also provided. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t s
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

variable {X : Type t} {Z : Type s} [MulAction C X] [MulAction G Z]
  [DecidableEq X] [DecidableEq Z]
  (π : G →* C) (U : List X) (V : List Z) (b n : ℕ)

def withBases (colors : List C → (Y → Option A) → (Y → Option A) → State C) :
    Methods G C Y A :=
  ⟨Sims.lifter π U V (b+n),colors⟩

variable [DecidableEq Y] [DecidableEq A]

def direct (L : List Y) : Methods G C Y A :=
  withBases π U V b n (fun S c e =>
    (Soluble.execute (Soluble.colorAtom c e) (Sims.member U b) 1 S L).state)

variable [Finite X] [Finite Z] (sx : Nat.card X ≤ b) (sz : Nat.card Z ≤ n)
    (bc : Sims.Base (⊤ : Subgroup C) U) (bg : Sims.Base (⊤ : Subgroup G) V)
include sx sz bc bg

omit [DecidableEq Y] [DecidableEq A] [MulAction G Y] in
theorem based (colors : List C → (Y → Option A) → (Y → Option A) → State C)
    (solve : ∀ S c e, (reply (colors S c e)).Correct
      (fun g => g ∈ groupOf S ∧ ∀ y, c y = e (g • y))) :
    Valid (withBases π U V b n colors) π :=
  ⟨Sims.lifter_exact π U V (Nat.add_le_add sx sz) bc bg,solve⟩

omit [MulAction G Y] in
theorem reference {L : List Y} (all : ∀ y, y ∈ L) :
    Valid (direct (A := A) π U V b n L) π := by
  refine based π U V b n sx sz bc bg _ ?_
  intro S c e g
  have inv : Records.Stable S L := fun _ _ _ _ => all _
  have h := Sims.colors U b sx bc c e 1 inv
  refine Iff.trans ?_ (h g)
  change (_ ∧ _) ↔ (1:C)⁻¹*g ∈ groupOf S ∧ _
  rw [inv_one,one_mul]
  exact and_congr_right fun _ =>
    ⟨fun t y _ => t y,fun t y => t y (all y)⟩

theorem explicit [Fintype Y] (d : Data G F C Y)
    {L : List Y} (all : ∀ y, y ∈ L) (r : G) (S : List G) (c e : Y → A) :
    let m := direct d.right U V b n L (A := A)
    (reply (d.run m r S c e (Sims.member V n) L).state).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ ∀ y, c y = e (g • y)) :=
  d.correct _ all (reference d.right U V b n sx sz bc bg all) (Sims.decides sz bg) r S c e

end QIso.Coupled
