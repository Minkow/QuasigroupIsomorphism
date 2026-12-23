import Quasigroup.PointCodeSaved
import Quasigroup.KnownBoardAllocation

/-! Fix the stored tables before certifying the group. Reparameterization may change the ambient permutations off the recorded support. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

def FundedBy (H : Subgroup (Perm α)) (d : Data α l) (n c : ℕ) (ε : ℝ) :=
  ∃ D : Cover H (space l).T, bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n ∧
    xi D.matrices.ker ≤ KnownBoard.allowance n c ε ∧
    ∀ (g : H) t, (g,t) ∈ D.joint ↔ (read d g.val).test (evaluate l t)

namespace FundedBy

theorem forget (h : FundedBy H d n c ε) : Funded H l n c ε := by
  obtain ⟨D,r,m,u⟩ := h
  exact ⟨D,r,m,fun g => read d g.val,u⟩

theorem restrict (h : FundedBy H d n c ε) (π : K →* H) (inj : Function.Injective π)
    (eq : ∀ g : K, Set.EqOn (π g).val g.val (used d)) :
    FundedBy K d n c ε := by
  obtain ⟨D,r,m,u⟩ := h
  refine ⟨D.pull π,(D.bits_pull π inj).trans r,?_,fun g t => ?_⟩
  · let f : (D.pull π).matrices.ker →* D.matrices.ker :=
      ((D.parent π).comp (D.pull π).matrices.ker.subtype).codRestrict _ (fun x => x.property)
    have i : Function.Injective f := fun _ _ e => Subtype.ext
      (D.parent_injective π inj (congrArg Subtype.val e))
    exact (xi_injective f i).trans m
  rw [← depends d (eq g)]
  exact u (π g) t

theorem initial (p : Funded H [] n c ε) : FundedBy H (empty α) n c ε := by
  obtain ⟨D,r,m,_⟩ := p
  refine ⟨D,r,m,fun g t => ?_⟩
  obtain ⟨x,h⟩ := D.full g
  have e : x = t := Subsingleton.elim (α := PUnit.{u+1}) _ _
  exact iff_of_true (e ▸ h) ((Probe.fixed_iff _).mpr (fun _ => rfl))

end FundedBy

def Accounts (s : State (Perm α)) (d : Data α l) (n c : ℕ) (ε : ℝ) :=
  ∀ g L, s = some (g,L) → FundedBy (groupOf L) d n c ε

theorem Accounts.forget (h : Accounts s d n c ε) : Allocation l n c ε s :=
  fun g L e => (h g L e).forget

theorem Accounts.sub (h : Accounts s d n c ε) (e : ∀ g, Sweep.Has s' g → Sweep.Has s g) :
    Accounts s' d n c ε := by
  rintro r L rfl
  cases s with
  | none => exact (show False from e r (Sweep.Motion.base r L)).elim
  | some a =>
    obtain ⟨u,T⟩ := a
    have p : groupOf L ≤ groupOf T := Soluble.narrow (r := r) (u := u) e
    exact (h u T rfl).restrict (Subgroup.inclusion p) (Subgroup.inclusion_injective p)
      (fun _ _ _ => rfl)

end QIso.PointCode

