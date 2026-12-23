import Quasigroup.LegalRows
import Quasigroup.Cocycle

/-! Derive the correction cocycle from the row extension tests.
Individual choices are made in the target. Their differences need
only be legal in one row. -/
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

namespace Laws
variable (U : Laws N L)

def pick (g : G) (j : J) := (U.localLift g j).choose

theorem picked (g : G) (j : J) : U.ok (N.shift (U.pick g j)*g) j :=
  (U.localLift g j).choose_spec

def err (g : G) : Space L.D := fun j => L.boundary (U.pick g j) j

theorem test (g : G) (j : J) (x : Space E) :
    U.ok (N.shift x*g) j ↔ L.boundary x j = U.err g j := U.unique (U.picked g j)

theorem simultaneous (g : G) (x : Space E) :
    (∀ j, U.ok (N.shift x*g) j) ↔ L.boundary x = U.err g :=
  (forall_congr' fun j => U.test g j x).trans funext_iff.symm

theorem all (g : G) : (∀ j, U.ok g j) ↔ U.err g = 0 := by
  have h := U.simultaneous g 0
  rwa [N.zero,one_mul,map_zero,eq_comm] at h

theorem minus (x : Space E) : U.err (N.shift x) = -L.boundary x := by
  have h : ∀ j, U.ok (N.shift (-x) * N.shift x) j := by
    rw [← N.add,neg_add_cancel]
    intro j
    rw [U.boundary,map_zero]
    rfl
  exact ((U.simultaneous _ _).mp h).symm.trans (map_neg _ x)

theorem at_target (g : G) (j : J) {v : Space L.D} {y : Space E}
    (h : L.boundary y (U.back g j) = v (U.back g j)) :
    L.boundary (N.action p g y) j = U.onD g v j := by
  rw [U.intertwine]
  have z := (L.moving (N.action p g) (U.back g)) (L.boundary y-v) j
    (by rw [Pi.sub_apply,h,sub_self])
  rw [map_sub,Pi.sub_apply] at z
  exact sub_eq_zero.mp z

theorem law (g h : G) : U.err (g*h) = U.err g + U.onD g (U.err h) := by
  funext j
  let x := U.pick g j
  let y := U.pick h (U.back g j)
  have a : U.ok (N.shift x*g) j := U.picked _ _
  have b : U.ok (N.shift y*h) (U.back (N.shift x*g) j) := by
    rw [U.source]; exact U.picked _ _
  have c := U.combine _ _ _ a b
  have e : N.shift x*g * (N.shift y*h) = N.shift (x+N.action p g y)*(g*h) := by
    rw [N.add,N.conjugate]
    group
  rw [e,U.test,map_add,Pi.add_apply,U.at_target g j (v := U.err h) (y := y) rfl] at c
  exact c.symm

def patch : letI := U.act; Patch G (Space L.D) := by
  letI := U.act
  exact {
    legal := fun g y => U.err g = y
    unique := fun g => ⟨_,rfl,fun _ e => e.symm⟩
    combine := fun g h _ _ e f => by rw [← e,← f]; exact U.law g h }

theorem patch_err (g : G) : letI := U.act; U.patch.error g = U.err g := by
  letI := U.act
  exact (U.patch.legal_iff _ _).mp rfl

def layer : letI := U.act; Layer U.patch π L.boundary := by
  letI := U.act
  exact {
    shift := N.shift
    active := fun x y => DFunLike.congr_fun (U.active x) y
    base := N.projected
    fiber := N.fiber
    minus := U.minus
    stable := by
      rintro g _ ⟨x,rfl⟩
      exact ⟨_,U.intertwine g x⟩ }

theorem base_test (u g : G) :
    (∃ h, π h = π (u*g) ∧ ∀ j, U.ok h j) ↔
      (LinearMap.range L.boundary).mkQ (U.err g) =
      (LinearMap.range L.boundary).mkQ (-(U.onD u⁻¹ (U.err u))) := by
  letI := U.act
  have t := U.layer.target u g 0
  simp only [Patch.reset,U.patch_err,zero_sub,smul_neg] at t
  simpa only [U.all] using t

end Laws
end QIso.Glue.Active
