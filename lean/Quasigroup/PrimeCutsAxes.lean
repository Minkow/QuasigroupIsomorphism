import Quasigroup.PrimeCutsSupport
import Quasigroup.PrimeCutsAtlas

/-! A common family of axes for the product quotient. Its full volume is exactly the product of the retained vector volumes, including all extension degrees. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

open Carry Wiring ExplicitPosition
variable {k h : ℕ}

def axes (x : rows D B) := axis ((B x.1).U x.2).A

omit [Fintype I] in
theorem each_prime (x : rows D B) : (axes D B x).p = (D x.1).p := prime _

omit [Fintype I] in
theorem each_size (i : I) (j : (B i).A.I) :
    Nat.card (axes D B ⟨i,j⟩).V =
      (D i).p ^ (((B i).A.T j).degree * ((B i).U j).A.width) := by
  change Nat.card (axis ((B i).U j).A).V = _
  rw [axis_size,((B i).A.T j).field_size,pow_mul]

theorem tuple :
    Nat.card (Wiring.Tuple (axes D B)) =
      ∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree * ((B i).U j).A.width) := by
  rw [Wiring.Tuple,Nat.card_pi,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ => each_size _ _ i j

omit [Fintype I] in
theorem entries (big : 2*(27000*(1+2*k))+10 ≤ l) (lim : h ≤ k*((l-10)/2))
    (x : rows D B) :
    ∃ F : ExplicitPosition.Factor.{u,u,u} (component D B x.1 x.2) (axes D B x) (2^h),
      F.slots ≤ arity k :=
  uniform_support ((B x.1).U x.2).A ((B x.1).rank x.2).2 big lim

end QIso.PrimeCuts

