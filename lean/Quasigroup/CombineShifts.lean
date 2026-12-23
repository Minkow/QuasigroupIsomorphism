import Quasigroup.ShiftReduce
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Recombine corrections inside the original translation group
by integer multiplication. It need not be decomposed explicitly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k}

structure Split (φ : ∀ k, R →+ B k) where
  detect : ∀ x y : R, (∀ k, φ k x = φ k y) → x = y
  scale : K → ℕ
  isolate : ∀ i j (x : R), scale i • φ j x = if i = j then φ j x else 0

namespace Split
variable [Fintype K] (d : Split φ)

def join (a : K → A) := ∑ k, d.scale k • a k

theorem select (L : A →+ R) (a : K → A) (j : K) :
    φ j (L (d.join a)) = φ j (L (a j)) := by
  rw [join,map_sum,map_sum]
  simp only [map_nsmul,d.isolate]
  simp

theorem combine (L : I → A →+ R) (x y : I → R) (a : K → A)
    (e : ∀ k i, φ k (x i) + φ k (L i (a k)) = φ k (y i)) :
    x + imageRows L (d.join a) = y := by
  funext i
  apply d.detect
  intro k
  change φ k (x i + L i (d.join a)) = _
  rw [map_add,d.select]
  exact e _ _

end Split
namespace Action
variable (P : Action G I A R) (b c : I → R)

def Equation (g : G) := P.project (P.error b g) = P.project (c-b)

def System (φ : ∀ k, R →+ B k) (g : G) :=
  ∀ k, (P.reduce (φ k)).Equation (φ k ∘ b) (φ k ∘ c) g

theorem component [AddCommGroup Z] (φ : R →+ Z) (g : G) :
    (P.reduce φ).Equation (φ ∘ b) (φ ∘ c) g ↔
      ∃ a, ∀ i, φ (P.move g b i) + φ (P.L i a) = φ (c i) := by
  rw [Equation,restore]
  apply exists_congr
  intro a
  rw [funext_iff]
  simp only [Pi.add_apply,move_reduce]
  rfl

theorem recombine [Fintype K] (d : Split φ) (g : G) :
    P.System b c φ g ↔ P.Equation b c g := by
  simp only [System,component]
  rw [Equation,restore]
  constructor
  · intro h
    choose a eq using h
    exact ⟨d.join a,d.combine _ _ _ _ eq⟩
  rintro ⟨a,h⟩ k
  refine ⟨a,fun i => ?_⟩
  rw [←map_add]
  exact congrArg (φ k) (congrFun h i)

end Action
end QIso.Shifts
