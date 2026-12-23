import Quasigroup.PrimarySeries

/-! The input from the graph routine is just its full transporter.
An implementation may solve the remaining system by tests, or use
an arbitrary solver returning the correct coset in the restricted group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable {P : Action G I A R}
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k}

open Short Schreier Glue
variable {b c : Pattern I R Z} {u : G} {S : List G}

abbrev Solver (P : Action G I A R) (φ : ∀ k, R →+ B k) (b c : Pattern I R Z) :=
  ∀ {u : G} {S : List G} (h : P.CoarseAnswer φ b c u S),
    {s : State (groupOf S) // (reply s).Correct (h.live.System b.times (P.target b c u) φ)}

variable (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)

def fromTests (s : ∀ {u : G} {S : List G} (h : P.CoarseAnswer φ b c u S),
    Schreier.Filter (h.live.System b.times (P.target b c u) φ)) :
    P.Solver φ b c :=
  fun h => ⟨_,h.system_correct (s h) member ok⟩

def fallback [Finite I] [∀ k, Finite (B k)] (D : List K) (full : ∀ k, k ∈ D) :
    P.Solver φ b c :=
  fromTests member ok (fun h => h.reference D full)

variable {N : Subgroup G} [N.Normal] (d : P.Layer N) [DecidableEq R] [Finite R] [Fintype K]
    (L : List b.Open) (cap : ℕ) (T : List N)

def recover (split : Split φ) (gen : groupOf T = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)
    (solver : P.Solver φ b c) (r : State G) (valid : (reply r).Correct (P.Coarse φ b c)) :
    {s : State G // (reply s).Correct (P.Exact b c)} :=
  match r with
  | none => ⟨none,rejected valid⟩
  | some (w,Y) =>
    let h : P.CoarseAnswer φ b c w Y := ⟨valid⟩
    ⟨_,h.recovered d L cap T member (solver h).val ok split gen all bound (solver h).property⟩

end Action
end QIso.Shifts
