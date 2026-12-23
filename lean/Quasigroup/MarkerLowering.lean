import Quasigroup.MarkerOrbitPart

/-! Unitriangular action on a three-step flag. The argument uses
additive subgroups and does not need a choice of block matrices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Subgroup
universe u v w i j
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {s r g : G} {P H : Subgroup G}

variable {X : Type v} [AddCommGroup X] [DistribMulAction G X] {L N : AddSubgroup X}

structure Lowers (L N : AddSubgroup X) (g : G) : Prop where
  all : ∀ x, g • x-x ∈ N
  middle : ∀ x ∈ N, g • x-x ∈ L
  bottom : ∀ x ∈ L, g • x = x

namespace Lowers
variable (h : Lowers L N g)

theorem keeps (h : Lowers L N g) {x} (m : x ∈ N) : g • x ∈ N :=
  by simpa only [sub_add_cancel] using N.add_mem (h.all x) m

theorem back (h : Lowers L N g) (x : X) : g⁻¹ • x-x ∈ N := by
  have e := N.neg_mem (h.all (g⁻¹ • x))
  rwa [smul_inv_smul,neg_sub] at e

theorem inv (h : Lowers L N g) : Lowers L N g⁻¹ := by
  refine ⟨h.back,?_,fun x m => inv_smul_eq_iff.mpr (h.bottom x m).symm⟩
  intro x m
  have e : g⁻¹ • x ∈ N := by simpa only [sub_add_cancel] using N.add_mem (h.back x) m
  have l := L.neg_mem (h.middle _ e)
  rwa [smul_inv_smul,neg_sub] at l

theorem mul (h : Lowers L N g) (k : Lowers L N r) : Lowers L N (g*r) := by
  constructor
  · intro x
    rw [mul_smul,←sub_add_sub_cancel (g • (r • x)) (r • x) x]
    exact N.add_mem (h.all _) (k.all _)
  · intro x m
    rw [mul_smul,←sub_add_sub_cancel (g • (r • x)) (r • x) x]
    exact L.add_mem (h.middle _ (k.keeps m)) (k.middle _ m)
  intro x m
  rw [mul_smul,k.bottom x m,h.bottom x m]

end Lowers

def lowering (G : Type u) [Group G] [DistribMulAction G X] (L N : AddSubgroup X) :
    Subgroup G where
  carrier := {g | Lowers L N g}
  one_mem' := ⟨by intro x; simp,by intro x _; simp,fun _ _ => one_smul _ _⟩
  mul_mem' := Lowers.mul
  inv_mem' := Lowers.inv

def PreservesBoth (L : AddSubgroup X) (s : G) :=
  (∀ x ∈ L, s • x ∈ L) ∧ (∀ x ∈ L, s⁻¹ • x ∈ L)

theorem lower_normal (l : PreservesBoth L s) (n : PreservesBoth N s) :
    ∀ g ∈ lowering G L N, s*g*s⁻¹ ∈ lowering G L N := by
  intro g h
  change Lowers L N g at h
  have eq (x : X) : (s*g*s⁻¹) • x - x = s • (g • (s⁻¹ • x) - s⁻¹ • x) := by
    rw [smul_sub,smul_inv_smul,mul_smul,mul_smul]
  constructor
  · intro x; rw [eq]; exact n.1 _ (h.all _)
  · intro x m; rw [eq]; exact l.1 _ (h.middle _ (n.2 x m))
  intro x m
  rw [mul_smul,mul_smul,h.bottom _ (l.2 x m),smul_inv_smul]


end QIso.Moving
