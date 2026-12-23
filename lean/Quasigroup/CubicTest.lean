import Quasigroup.CubicDirect
import Quasigroup.CubicExtension

/-! The small-module criterion for single sign or rotation
planes in any three disjoint special linear blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type w} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

namespace PlanarSL
open Matrix Cross
variable [Field K] [Fintype I] [DecidableEq I] {c : I}

variable {G W : Type w} [Group G] [Group W] {q : ℕ} 
    {f : (Fin 3 → SL K I) →* W} {s : Fin 3 → G} {π : G →* W}

def letters (K : Type v) [Field K] (p : ℕ) (a : I) (i : Fin 3) := planeLetter K p i a

def product3 (ρ : Rep G M) (s : Fin 3 → G) :=
  (act ρ (s 0)-1) * (act ρ (s 1)-1) * (act ρ (s 2)-1)

theorem product_word (ρ : Rep G M) (s : Fin 3 → G) :
    product3 ρ s = word ρ s [0,1,2] := by
  rw [product3,word_cons,word_cons,word_cons,word_nil,mul_one,mul_assoc]

variable [Fact p.Prime] [CharP K p]
    (x : a ≠ b) (y : c ≠ a) (z : c ≠ b) (space : 2*d < Fintype.card I ^ 3)
include x y z space

theorem grid_test (f : (Fin 3 → SL K I) →* W) :
    Tested (f ∘ letters K p a) [0,1,2] p d := by
  intro Y _ _ n order h ρ
  have e : Nat.card Y ^ 2 < p^(Fintype.card I ^ 3) := by
    rw [order,←pow_mul,mul_comm n]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
      ((Nat.mul_le_mul_left 2 h).trans_lt space)
  rw [←product_word]
  exact grid_direct ((act ρ).comp f) order e x y z

theorem fixed_small [Finite M] (f : (Fin 3 → SL K I) →* W) (sur : Function.Surjective π)
    (pg : IsPGroup p π.ker) (comm : ∀ i j, Commute (s i) (s j))
    (cop : q.Coprime p) (per : ∀ i, s i^q = 1)
    (pos : ∀ i, π (s i) = f (letters K p a i))
    (order : Nat.card M = p^d) (ρ : Rep G M) :
    product3 ρ s = 0 ∧ product3 ρ (fun i => (s i)⁻¹) = 0 := by
  have t : Tested (π ∘ s) [0,1,2] p d := by
    rw [show π ∘ s = f ∘ letters K p a from funext pos]
    exact grid_test x y z space f
  rw [product_word,product_word]
  exact ⟨lift_word π sur pg comm cop per t order le_rfl ρ,
    lift_inverse π sur pg comm cop per t order le_rfl ρ⟩

end PlanarSL
end QIso.Planes
