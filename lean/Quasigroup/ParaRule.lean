import Quasigroup.ParaShift

/-! Only additivity on the legal parameters and equivariance on
one pair at a time will be needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

variable {s : Shape K} {U : Type w} [AddCommGroup U]
    {T : I → I → K → U → U} {F : Matrix I I K → U}

variable [Fintype I]

structure Rule (s : Shape K) (T : I → I → K → U → U) (F : Matrix I I K → U) : Prop where
  add : ∀ X Y, s.Good X → s.Good Y → F (X+Y) = F X + F Y
  move : ∀ k i t, k ≠ i → ∀ X, s.Good X → s.Good (s.shift k i t X) →
    F (s.shift k i t X) = T k i t (F X)

namespace Rule
variable (h : Rule s T F)
include h

theorem zero : F 0 = 0 := by
  have e := h.add 0 0 .zero .zero
  rwa [zero_add,eq_comm,add_eq_left] at e

theorem left (ij : i ≠ j) (ki : k ≠ i) (t z : K) :
    F (s.pair i j z) + F (s.pair k j (t*z)) = T k i t (F (s.pair i j z)) := by
  have e := h.move k i t ki _ (.entry i j z) (s.translate ij k t z)
  rwa [s.move ij,h.add _ _ (.entry ..) (.entry ..)] at e

theorem right (ij : i ≠ j) (kj : k ≠ j) (t z : K) :
    F (s.pair i j z) + F (s.pair i k (z*s.σ t)) = T k j t (F (s.pair i j z)) := by
  rw [s.exchange i j,s.exchange i k,map_mul_star]
  exact h.left ij.symm kj t _
where
  map_mul_star : s.star (z*s.σ t) = t*s.star z := by
    rw [mul_comm,s.star_mul,s.invol,mul_comm]

theorem read {A : Type r} [AddCommGroup A] (ij : i ≠ j) (ki : k ≠ i)
    (ev : U →+ A) (unchanged : ∀ v, ev (T k i 1 v) = ev v) (z : K) :
    ev (F (s.pair k j z)) = 0 := by
  have e := congrArg ev (h.left ij ki 1 z)
  rw [one_mul,map_add,unchanged] at e
  exact add_eq_left.mp e

theorem agree {D : Matrix I I K → U} (g : Rule s T D)
    (spare : ∀ i : I, ∃ j, j ≠ i) (off : ∀ i j, i ≠ j → ∀ z, F (s.pair i j z) = D (s.pair i j z))
    (X : Matrix I I K) (m : s.Good X) : F X = D X := by
  induction m with
  | zero => rw [h.zero,g.zero]
  | add a b x y => rw [h.add _ _ a b,g.add _ _ a b,x,y]
  | entry i j z =>
    by_cases eq : i = j
    · subst j
      obtain ⟨l,ne⟩ := spare i
      have a := h.left ne ne.symm 1 z
      rw [one_mul,off l i ne,←g.left ne ne.symm,one_mul] at a
      exact add_left_cancel a
    exact off i j eq z

end Rule

end QIso.Parabolic
