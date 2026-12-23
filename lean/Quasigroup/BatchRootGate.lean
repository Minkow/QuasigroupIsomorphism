import Quasigroup.BatchRootSelect

/-! Filter the original parameter coset by the prescribed name image. Old points are then moved by the given action and selected roots have fixed slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

def names (s : State G) : BatchWalk.Track G V.Names V.Names where
  out := s
  maps := {
    act g _ := U.names.ρ g
    triple := by
      intro g h k u _ _ _ _ e x y r
      subst u
      change U.names.ρ k x = U.names.ρ h y at r
      simp only [map_mul,map_inv,Perm.mul_apply,r,Perm.inv_apply_self]
  }

def mark (i x : V.Names) : ULift.{u} Bool := ⟨decide (x = i)⟩

include m in
theorem names_cap : Nat.card V.Names ≤ n :=
  (Nat.card_le_card_of_surjective V.label Quotient.mk_surjective).trans m.size

def gate (s : State G) :=
  BatchWalk.paint a (names U s).maps ((names_cap (V := V) m).trans
    ((binary m.big).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by unfold width; omega))))) (mark i) (mark j)

theorem gate_iff (s : State G) (g : G) :
    Has (gate U i j a m s).state g ↔ Has s g ∧ U.names.ρ g i = j := by
  rw [gate,Has,←(BatchWalk.paint _ _ _ _ _).correct]
  constructor
  · rintro ⟨h,p⟩
    exact ⟨h,(decide_eq_decide.mp (congrArg ULift.down (p i))).mp rfl⟩
  rintro ⟨h,t⟩
  refine ⟨h,fun x => congrArg ULift.up (decide_eq_decide.mpr ?_)⟩
  change x = i ↔ U.names.ρ g x = j
  rw [←t,(U.names.ρ g).injective.eq_iff]

def initial (s : State G) : BatchWalk.Track G (Slots V M i) (Slots V M i) where
  out := s
  maps := {
    act g _ := sumCongr (U.old g) (Equiv.refl _)
    triple := by
      intro g h k u _ _ _ _ e x y t
      subst u
      rcases x with x|x <;> rcases y with y|y <;>
        simp only [sumCongr_apply,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
          Sum.inr.injEq,reduceCtorEq,refl_apply] at t ⊢
      · simp only [map_mul,map_inv,Perm.mul_apply,t,Perm.inv_apply_self]
      exact t
  }
end QIso.BatchRoot

