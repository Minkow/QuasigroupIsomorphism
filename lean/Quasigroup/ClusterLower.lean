import Quasigroup.ClusterObservation

/-! A packing of qualifying slopes forces a large span in a single observation. All translations are charged as extra input names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {I : Type w} [Fintype I] {J : Type t} [Fintype J]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) Y]
  {B : I → X →+ Y} {R : ℕ}
variable {b : ℕ} (T : X → Finset Y)
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {xs : List X}

open Interpolate

omit [Fintype X] [DecidableEq X] in
theorem kept_point {A : Type s} [Fintype A] (S : Finset X) (f : A → X) (a : X)
    {v : A} (h : v ∈ kept S f a) : a+f v ∈ S := (mem_filter.mp h).2

theorem witness (J : Type t) [Fintype J] (full : ∀ x, x ∈ xs)
    (mem : ∀ i, B i ∈ slopes b xs T) (large : Strong (ZMod p) B R)
    (room : p^(Fintype.card I * Fintype.card J) ≤ R) :
    ∃ (x : J → X) (a : I → X), p^(Fintype.card J * Fintype.card I) ≤
      b^Fintype.card I * Nat.card (generated T p x a) := by
  obtain ⟨x,hx⟩ := independent (J := J) large room
  choose c hc using fun i => (slope_iff full _).mp (mem i)
  let S := fun i => winning T (fun y => B i y+c i)
  obtain ⟨a,ha⟩ := shifts S hc x p
  refine ⟨x,a,product_bound T hx a c (fun i => kept (S i) (box x) (a i)) ?_ ha⟩
  intro i z h
  exact (win_iff _ _ _).mp (kept_point (S i) (box x) (a i) h)

def Excluded (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y]
    (A : Finset (X →+ Y)) (r R : ℕ) :=
  ∀ B : Fin r → X →+ Y, (∀ i, B i ∈ A) → ¬ Strong (ZMod p) B R

def SpanBound (p : ℕ) [Fact p.Prime] (r t u : ℕ) :=
  ∀ (x : Fin t → X) (a : Fin r → X), Nat.card (generated T p x a) ≤ p^u

theorem exclude {r t u s : ℕ} (full : ∀ x, x ∈ xs)
    (rate : b ≤ p^s) (room : p^(r*t) ≤ R) (gap : s*r+u < t*r)
    (bound : SpanBound T p r t u) : Excluded p (slopes b xs T) r R := by
  intro C mem large
  obtain ⟨x,a,h⟩ := witness (B := C) T (Fin t) full mem large
    (by simpa only [Fintype.card_fin] using room)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  have e := h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left rate _) (bound x a))
  rw [← pow_mul,← pow_add] at e
  exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt gap).not_ge e

end QIso.Cluster

