import Quasigroup.StarPermutation

/-! The antipode at one coordinate depends only on its mate.
Fixed coordinates inherit a genuine star ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

structure Matching (E : I → Type v) [∀ i, Ring (E i)] [StarRing (∀ i, E i)] where
  mate : I → I
  twice : Function.Involutive mate
  send : ∀ i, star (block E (mate i)) = block E i

def pairing [∀ i, Nontrivial (E i)] (simple : ∀ i, Indecomposable (E i)) :
    Matching E := by
  let f i := (nonzero E i).choose
  have h (i : I) : star (block E (f i)) = block E i := hit E simple _ _ (nonzero E i).choose_spec
  refine ⟨f,?_,h⟩
  intro i
  apply injective E
  rw [← star_star (block E (f (f i))),h,h]

namespace Matching
variable {E} (D : Matching E)

theorem local_star {i : I} {x y : ∀ j, E j} (h : x (D.mate i) = y (D.mate i)) :
    star x i = star y i := by
  have t : block E (D.mate i)*x = block E (D.mate i)*y := by
    funext j
    by_cases e : j = D.mate i
    · subst j
      rw [Pi.mul_apply,Pi.mul_apply,h]
    rw [Pi.mul_apply,Pi.mul_apply,off E e,zero_mul,zero_mul]
  have k := congrArg star t
  rw [star_mul,star_mul,D.send] at k
  simpa only [Pi.mul_apply,at_self,mul_one] using congrFun k i

theorem one (i : I) {x : ∀ j, E j} (h : x (D.mate i) = 1) : star x i = 1 :=
  (D.local_star (y := 1) h).trans (congrFun (star_one (∀ j, E j)) i)

def reverse (i : I) (a : E i) := star (Pi.single i a : ∀ j, E j) i

theorem projects {i : I} (eq : D.mate i = i) (x : ∀ j, E j) :
    reverse i (x i) = star x i :=
  D.local_star (by rw [eq,Pi.single_eq_same])

def fixed (i : I) (eq : D.mate i = i) : StarRing (E i) where
  star := reverse i
  star_involutive a := by
    change reverse i (star (Pi.single i a : ∀ j, E j) i) = _
    rw [D.projects eq,star_star,Pi.single_eq_same]
  star_add a b := by
    let x : ∀ j, E j := Pi.single i a
    let y : ∀ j, E j := Pi.single i b
    have p : (x+y) i = a+b := by simp [x,y]
    change reverse i (a+b) = star x i + star y i
    rw [← p,D.projects eq,star_add,Pi.add_apply]
  star_mul a b := by
    let x : ∀ j, E j := Pi.single i a
    let y : ∀ j, E j := Pi.single i b
    have p : (x*y) i = a*b := by simp [x,y]
    change reverse i (a*b) = star y i * star x i
    rw [← p,D.projects eq,star_mul,Pi.mul_apply]

end Matching
end QIso.StarBlocks
