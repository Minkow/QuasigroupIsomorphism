import Quasigroup.FlattenScalar

/-! Translate a candidate into tests on one ambient change of variables. A failure compares rigid data. The other tests prescribe a map or a quadratic coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}

inductive Condition (X : Type a) (Y : Type b) [AddCommGroup X] [AddCommGroup Y] where
  | fail
  | linear (L : X →+ X) (M : Y →+ Y)
  | quad {n : ℕ} (positive : 0 < n) (q : Scalar X n) (r : Scalar Y n)

open Condition

def Holds (e : X ≃+ Y) : Condition X Y → Prop
  | .fail => False
  | .linear L M => ∀ x, e (L x) = M (e x)
  | .quad _ q r => ∀ x, q.value x = r.value (e x)

def Meets (e : X ≃+ Y) (L : List (Condition X Y)) := ∀ c ∈ L, Holds e c

theorem meet_one (e : X ≃+ Y) (c : Condition X Y) : Meets e [c] ↔ Holds e c := by
  simp [Meets]

theorem meet_append (e : X ≃+ Y) (L M : List (Condition X Y)) :
    Meets e (L++M) ↔ Meets e L ∧ Meets e M := by
  simp only [Meets,List.mem_append,or_imp,forall_and]

def concatenate (L : Fin n → List (Condition X Y)) :=
  (List.ofFn L).flatten

theorem meet_all (e : X ≃+ Y) (L : Fin n → List (Condition X Y)) :
    Meets e (concatenate L) ↔ ∀ i, Meets e (L i) := by
  constructor
  · intro h i c m
    exact h _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩)
  intro h c m
  obtain ⟨l,a,v⟩ := List.mem_flatten.mp m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
  exact h i c v

theorem concatenate_length (L : Fin n → List (Condition X Y)) :
    (concatenate L).length = ∑ i, (L i).length := by
  rw [concatenate,List.length_flatten,List.map_ofFn, List.sum_ofFn]
  rfl

theorem meet_linear (e : X ≃+ Y) (L : X →+ X) (M : Y →+ Y) :
    Holds e (linear L M) ↔ Cluster.act e e L = M := by
  constructor
  · intro h
    ext x
    obtain ⟨u,rfl⟩ := e.surjective x
    rw [Cluster.square]
    exact h u
  rintro rfl x
  exact (Cluster.square e e L x).symm

end QIso.Flatten

