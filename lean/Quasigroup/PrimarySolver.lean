import Quasigroup.AdicSolver
import Quasigroup.PrimaryLayers

/-! Invoke a subgroup solver on the actual prime sections of
the compatible quotient. Feed the resulting state to the correction routine. -/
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

open Gluing.Calls
variable [Finite G] [Finite A] {a : ℕ} (size : Nat.card A ≤ 2^a)
    {p e : K → ℕ} [∀ k, Fact (p k).Prime]
    (f : ∀ k, ℤ →+ B k) (onto : ∀ k, Function.Surjective (f k))
    (kill : ∀ k, ∀ x : B k, p k ^ e k • x = 0)
    {T : K → Set (Fin 3 → groupOf S)}
    (valid : ∀ k, ∀ s ∈ T k, Cross.Screen.{u,max w l} s (p k) a)
    (solve : ∀ k, Adic.PrimeSolver.{u,w,max w l} (h.piece k).perm (p k) (T k))

def runPrimary (k : K) {H : groupOf S → Prop} {n : ℕ} (d : Result H n) :
    Result (fun g => H g ∧ h.localGoal k g) (n+e k) := by
  letI := Adic.perm (h.piece k).perm (B k)
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  let D := Adic.digits (h.piece k).perm ((h.piece k).ambient _ (h.source k))
    (f k) (onto k) (kill k) (solve k)
    (fun s m => (h.piece k).quotient_test (kill k) size (valid k s m) _ (h.source k))
    (h.down k).descend ((h.piece k).goal _ _ (h.goal k)) d
  exact D.change fun g =>
    and_congr_right' ((h.piece k).equation_iff _ _ (h.source k) (h.goal k) g)

variable (D : List K) (full : ∀ k, k ∈ D)
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)

def runAll :
    Result (h.live.System b.times (P.target b c u) φ) (D.map e).sum :=
  combine h.localGoal e (h.runPrimary size f onto kill valid solve)
    (initial (Sims.member_subtype ok _) _ (internal_all S)) D full

variable {N : Subgroup G} (d : P.Layer N) [DecidableEq R] (L : List b.Open)
    (cap : ℕ) (V : List N)

def runBack :=
  h.back d L cap V member (h.runAll size f onto kill valid solve D full ok).state

theorem runBack_correct [N.Normal] [Finite R] [Fintype K] (split : Split φ)
    (gen : groupOf V = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap) :
    (reply (h.runBack size f onto kill valid solve D full ok d L cap V)).Correct
      (P.Exact b c) :=
  h.recovered d L cap V member _ ok split gen all bound
    (h.runAll size f onto kill valid solve D full ok).correct

theorem runBack_size {x : G} {U : List G}
    (eq : h.runBack size f onto kill valid solve D full ok d L cap V = some (x,U)) :
    2^U.length ≤ Nat.card (groupOf S) * Nat.card (N.subgroupOf (groupOf S)) :=
  h.back_size d L cap V member _ ok (h.runAll size f onto kill valid solve D full ok).small eq

end QIso.Shifts.Action.CoarseAnswer
