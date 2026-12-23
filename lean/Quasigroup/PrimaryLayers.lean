import Quasigroup.ShiftRefined
import Quasigroup.PrimarySeries

/-! Connect the induced filtration to the actual test compiler
and the inverse translation step for primary components. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Action.CoarseAnswer
open Short Schreier Glue
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}
  {P : Action G I A R}
  {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
  {φ : ∀ k, R →+ B k} {b c : Pattern I R Z} {u : G} {S : List G}

variable (h : P.CoarseAnswer φ b c u S) [Finite I] [∀ k, Finite (B k)]

variable (p e : K → ℕ) [∀ k, Fact (p k).Prime] (f : ∀ k, ℤ →+ B k)
  (onto : ∀ k, Function.Surjective (f k)) (kill : ∀ k, ∀ x : B k, p k ^ e k • x = 0)

include onto kill in
theorem plain (k : K) : h.Flag k (e k) (p k ^ Nat.card b.Open) :=
  (h.piece k).primary_fallback _ (h.source k) (f k) (onto k) (kill k)

include onto kill in
theorem plain_cost (D : List K) (full : ∀ k, k ∈ D) :
    (h.tests (h.plain p e f onto kill) D full).tests.length = (D.map e).sum :=
  h.length _ D full

variable [Finite A] {a : ℕ} (size : Nat.card A ≤ 2^a)
    {n cap : K → ℕ} {T : K → Set (Fin 3 → groupOf S)}
    (base : ∀ k, Adic.PrimeFlags.{u,w,max w l} (h.piece k).perm (p k) (T k) (n k) (cap k))
    (valid : ∀ k, ∀ s ∈ T k, Cross.Screen.{u,max w l} s (p k) a)

include onto kill size base valid

theorem refined (k : K) : h.Flag k (e k * n k) (cap k) :=
  (h.piece k).small_flags _ (h.source k) (f k) (onto k) (kill k) size (base k) (valid k)

theorem refined_cost (D : List K) (full : ∀ k, k ∈ D) :
    (h.tests (h.refined p e f onto kill size base valid) D full).tests.length =
      (D.map fun k => e k * n k).sum :=
  h.length _ D full

theorem refined_correct (D : List K) (full : ∀ k, k ∈ D) (member : G → List G → Bool)
    (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U) {N : Subgroup G}
    (d : P.Layer N) [DecidableEq R] (L : List b.Open) (r : ℕ) (V : List N)
    [N.Normal] [Finite R] [Fintype K] (split : Split φ) (gen : groupOf V = ⊤)
    (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ r) :
    (reply (h.execute (h.tests (h.refined p e f onto kill size base valid) D full)
      member d L r V)).Correct (P.Exact b c) :=
  h.execute_correct _ member ok d L r V split gen all bound

end QIso.Shifts.Action.CoarseAnswer
