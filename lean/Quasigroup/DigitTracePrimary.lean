import Quasigroup.DigitTraceZero
import Quasigroup.DigitTraceEach
import Quasigroup.PrimarySolver

/-! Read off the same quotient digits and targets as the primary comparison and concatenate their charges without restarting the search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost Gluing Gluing.Calls Short Shifts Schreier Glue
universe u v w
variable {G : Type u} [Group G] {A : Type u} [AddCommGroup A]
    {I : Type u} {R : Type v} [AddCommGroup R] {Z : Type w}
    {P : Action G I A R} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k} {b c : Pattern I R Z} {u : G} {S : List G}
    (h : P.CoarseAnswer φ b c u S) [Finite I] [∀ k, Finite (B k)]
    [Finite G] [Finite A] {a : ℕ} (size : Nat.card A ≤ 2^a)
    {p e : K → ℕ} [∀ k, Fact (p k).Prime]
    (f : ∀ k, ℤ →+ B k) (onto : ∀ k, Function.Surjective (f k))
    (kill : ∀ k, ∀ x : B k, p k ^ e k • x = 0)
    (q : ∀ k, Adic.Prepared (h.piece k).perm (p k) a)
    {r : Prices} (avail : ∀ k, 0 < e k → Priced (q k) r)
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 205000
set_option synthInstance.maxSize 11100

def primary (k : K) {H : groupOf S → Prop} {n : ℕ} (d : Result H n) (s : Log d.calls r) :
    Log (h.runPrimary size f onto kill (T := fun i => (q i).tests)
      (fun i => (q i).valid) (fun i => (q i).solve) k d).calls r := by
  letI := Adic.perm (h.piece k).perm (B k)
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  exact withZero ((h.piece k).ambient _ (h.source k)) (f k) (onto k) (kill k) (q k)
    (fun t m => (h.piece k).quotient_test (kill k) size ((q k).valid t m) _ (h.source k))
    (h.down k).descend ((h.piece k).goal _ _ (h.goal k)) d s (avail k)

variable (D : List K) (full : ∀ k, k ∈ D)
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def all :
    Log (h.runAll size f onto kill (T := fun i => (q i).tests)
      (fun i => (q i).valid) (fun i => (q i).solve) D full ok).calls r :=
  collect h.localGoal e
    (h.runPrimary size f onto kill (T := fun i => (q i).tests)
      (fun i => (q i).valid) (fun i => (q i).solve))
    (primary h size f onto kill q avail)
    (Calls.initial (Sims.member_subtype ok _) _ (internal_all S)) D full

end QIso.DigitTrace

