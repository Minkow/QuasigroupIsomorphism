import Quasigroup.ResidualOrigin
import Quasigroup.CommonChoice

/-! A test at a conjugate triple and the same test before conjugation.
The hypotheses on a good slot are tested only on vectors supported
there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module
namespace Slots
variable (S : Slots N p) [DecidableEq I]

def test (g h t : G) (i : I) :=
  S.back g i = i ∧ S.back h i = i ∧ S.back t i = i ∧
  ∀ x, Gluing.triple (N.action p g) (N.action p h) (N.action p t) (Pi.single i x) i = 0

omit [DecidableEq I] in
theorem diff_single {g : G} {i : I} (e : S.back g i = i) (x : Space E) (z : x i = 0) :
    Gluing.diff (N.action p g) x i = 0 := by
  change N.action p g x i - x i = 0
  rw [z,sub_zero]
  exact S.single g x i (by rw [e,z])

theorem local_test {g h t : G} {i : I} (ok : S.test g h t i) (x : Space E) :
    Gluing.triple (N.action p g) (N.action p h) (N.action p t) x i = 0 := by
  obtain ⟨a,b,c,d⟩ := ok
  have v : (x-Pi.single i (x i)) i = 0 := by rw [Pi.sub_apply,Pi.single_eq_same,sub_self]
  have q : Gluing.triple (N.action p g) (N.action p h) (N.action p t)
      (x-Pi.single i (x i)) i = 0 :=
    S.diff_single a _ (S.diff_single b _ (S.diff_single c _ v))
  rwa [map_sub,Pi.sub_apply,d,sub_zero] at q

end Slots

namespace Laws
variable (U : Laws N L)

def delta (g h t : G) := Gluing.triple (U.onD g) (U.onD h) (U.onD t)

theorem move_difference (c g : G) (x : Space L.D) :
    Gluing.diff (U.onD (c*g*c⁻¹)) (U.onD c x) = U.onD c (Gluing.diff (U.onD g) x) := by
  change U.onD (c*g*c⁻¹) (U.onD c x) - U.onD c x = U.onD c (U.onD g x - x)
  rw [map_sub,← LinearMap.comp_apply (U.onD (c*g*c⁻¹)),← U.on_mul,inv_mul_cancel_right,U.on_mul,
    LinearMap.comp_apply]

theorem commute_delta (c g h t : G) (x : Space L.D) :
    U.delta (c*g*c⁻¹) (c*h*c⁻¹) (c*t*c⁻¹) (U.onD c x) = U.onD c (U.delta g h t x) := by
  simp only [delta,Gluing.triple,LinearMap.comp_apply,U.move_difference]

variable (S : Slots N p) [DecidableEq I] [DecidableEq J]

include S in
theorem descend_test (c g h t : G) {a : ℕ}
    (zero : ∀ y ∈ Clear L a, (Image L).mkQ (U.delta (c*g*c⁻¹) (c*h*c⁻¹) (c*t*c⁻¹) y) = 0)
    (x : Space L.D) (hx : x ∈ Clear L a) : (Image L).mkQ (U.delta g h t x) = 0 := by
  have z := zero _ ((U.motion S c).annihilator hx)
  rw [U.commute_delta] at z
  have q := (U.motion S c⁻¹).preserves_image ((Submodule.Quotient.mk_eq_zero _).mp z)
  rw [← LinearMap.comp_apply,← U.on_mul,inv_mul_cancel,U.on_id,LinearMap.id_apply] at q
  exact (Submodule.Quotient.mk_eq_zero _).mpr q

end Laws
end QIso.Glue.Active
