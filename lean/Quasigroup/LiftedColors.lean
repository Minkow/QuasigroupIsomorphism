import Quasigroup.ProjectActions

/-! The sole color problem left by the product reduction is phrased
on the original positions of the last board, with the computed lifts. -/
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

variable {a : Board G} {k : ℕ}
    (r : Board.Route a (removed π b) (A.card*d) k)

open Schreier

def ByLists (π : G →* C) (U : List X) (V : List Y) (m d b : ℕ) (S : List G) (a : Board G)
    (test : List C → (a.X → Option ℕ) → (a.X → Option ℕ) → State C) : Prop :=
  ∀ T f h, (reply (test T f h)).Correct (fun c => c ∈ groupOf T ∧
    ∀ y, f y = h ((lift π U V m d b S c) • y))

def Endpoint.usingLists
    (test : List C → (r.last.X → Option ℕ) → (r.last.X → Option ℕ) → State C)
    (valid : ByLists π U V m d b S r.last test) (data : r.need) : a.Answer := by
  let σ := paired π (finalPart G b)
  have full := onto π _ e.full
  have ker := (kernel π (finalPart G b)).le
  let ρ := (Board.descends σ full ker r.fixed).choose
  letI := Board.byRight (b := r.last) ρ
  refine r.finish σ full ker _ (Sims.decides sizeG baseG) S gen
    (Coupled.withBases π U V m d test) ?_ data
  apply Coupled.based π U V m d sizeC sizeG baseC baseG
  intro T f h c
  refine (Iff.trans ?_ (valid T f h c))
  have e' : ρ (1,c) = MulAction.toPermHom G r.last.X (lift π U V m d b S c) :=
    (actions sizeC sizeG baseC baseG gen room e r.fixed c 1).1
  exact and_congr_right fun _ => forall_congr' fun y => by
    change f y = h (ρ (1,c) y) ↔ _
    rw [e']
    rfl

end QIso.Separation
