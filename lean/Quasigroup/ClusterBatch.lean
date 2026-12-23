import Quasigroup.ClusterCompute
import Quasigroup.MedianOutput

/-! Combine the component searches. Taking their union avoids selecting a distinguished member. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
attribute [local instance] QIso.Interpolate.homEq
variable {X : Type u} [AddCommGroup X] [Fintype X] {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {A F : Finset (X →+ Y)} {R : ℕ}
open Median
variable [DecidableEq X] [Fintype Y] {xs : List X} {ys : List Y} {K p r : ℕ}
  {L : X →+ Y}

def table (F : Finset (X →+ Y)) (xs : List X) (ys : List Y) (K : ℕ) :=
  F.biUnion fun f => compute F f xs ys K

def readHom (P : Finset (X × Y)) : X →+ Y :=
  if h : ∀ x y, read P (x+y) = read P x + read P y then AddMonoidHom.mk' (read P) h else 0

def centers (A : Finset (X →+ Y)) (R : ℕ) (xs : List X) (ys : List Y) (K : ℕ) :=
  (blocks A R).image fun F => readHom (table F xs ys K)

def outputs (A : Finset (X →+ Y)) (R : ℕ) (xs : List X) (ys : List Y) (K : ℕ) :=
  (blocks A R).biUnion fun F => values (table F xs ys K)

def errors (A : Finset (X →+ Y)) (R : ℕ) (xs : List X) (ys : List Y) (K : ℕ) :=
  (blocks A R).biUnion fun F => tests xs (table F xs ys K)

def Clear (A : Finset (X →+ Y)) (R : ℕ) (xs : List X) (ys : List Y) (K : ℕ) :=
  (∀ y ∈ outputs A R xs ys K, y = 0) ∧ (∀ f ∈ errors A R xs ys K, f = 0)

instance clearDecidable : Decidable (Clear A R xs ys K) :=
  inferInstanceAs (Decidable ((∀ y ∈ outputs A R xs ys K, y = 0) ∧
      (∀ f ∈ errors A R xs ys K, f = 0)))

theorem table_spec (ne : F.Nonempty) (bound : Bounded F K)
    (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys) :
    Names (table F xs ys K) (middle F) := by
  intro z
  rw [table,mem_biUnion]
  constructor
  · exact fun ⟨f,h,v⟩ => (computes h bound fx fy _).mp v
  obtain ⟨f,h⟩ := ne
  exact fun v => ⟨f,h,(computes h bound fx fy _).mpr v⟩

omit [Fintype Y] in
theorem decoding {U : AddSubgroup (X × Y)} {P : Finset (X × Y)}
    (fx : ∀ x, x ∈ xs) (rep : Names P U) (clean : Clean xs P) :
    (readHom P).graph = U := by
  rw [readHom,dif_pos (read_add fx rep clean)]
  exact graph fx rep clean

theorem ok (a : Clear A R xs ys K) (m : F ∈ blocks A R) :
    Clean xs (table F xs ys K) :=
  ⟨fun y h => a.1 y (mem_biUnion.mpr ⟨F,m,h⟩),
   fun f h => a.2 f (mem_biUnion.mpr ⟨F,m,h⟩)⟩

end QIso.Cluster

