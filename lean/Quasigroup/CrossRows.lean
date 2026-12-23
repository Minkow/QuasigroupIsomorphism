import Quasigroup.ResidualReturn

/-! The representative between different tables need not be a group
element of the source. Identify its target labels with the source
ones, and keep its legal rows as a separate right torsor. -/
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

structure Comparison (U : Laws N L) where
  allowed : G → J → Prop
  lifts : ∀ j, ∃ x, allowed (N.shift x) j
  next : ∀ h g j, allowed h j → U.ok g (U.back h j) → allowed (h*g) j
  diff : ∀ h g j, allowed h j → allowed g j → U.ok (h⁻¹*g) (U.back h j)

namespace Comparison
variable {U : Laws N L} (C : Comparison U)

def target : Space L.D := fun j => -(L.boundary (C.lifts j).choose j)

theorem row {x : Space E} {j : J} (h : C.allowed (N.shift x) j) (g : G) :
    C.allowed g j ↔ U.err g j = -L.boundary x j := by
  have eq : C.allowed g j ↔ U.ok ((N.shift x)⁻¹*g) (U.back (N.shift x) j) := by
    refine ⟨C.diff _ _ _ h,fun e => ?_⟩
    simpa only [mul_inv_cancel_left] using C.next _ _ _ h e
  rw [eq,U.fixed,id_eq,← N.neg,U.test,map_neg,Pi.neg_apply,eq_comm]

theorem all (g : G) : (∀ j, C.allowed g j) ↔ U.err g = C.target :=
  (forall_congr' fun j => C.row (C.lifts j).choose_spec g).trans funext_iff.symm

theorem coset_iff {r : G} (h : ∀ j, C.allowed r j) (g : G) :
    (∀ j, C.allowed g j) ↔ ∀ j, U.ok (r⁻¹*g) j := by
  letI := U.act
  have eq : U.patch.error r = C.target := (U.patch_err r).trans ((C.all _).mp h)
  rw [C.all,U.all,← U.patch_err,← U.patch_err]
  exact U.patch.full_coset eq g

theorem correction (g : G) (x : Space E) :
    (∀ j, C.allowed (N.shift x*g) j) ↔ L.boundary x = U.err g - C.target := by
  rw [C.all,U.law,U.minus,U.active,LinearMap.id_apply,neg_add_eq_sub,sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm,eq_comm]

theorem fiber (g : G) :
    (∃ h, π h = π g ∧ ∀ j, C.allowed h j) ↔
    (Laws.Image L).mkQ (U.err g) = (Laws.Image L).mkQ C.target := by
  letI := U.act
  have e := U.layer.solves g C.target
  simp only [U.patch_err] at e
  simpa only [C.all] using e

theorem empty_iff : (¬∃ g, ∀ j, C.allowed g j) ↔
    ∀ g, U.err g - C.target ∉ LinearMap.range L.boundary := by
  constructor
  · rintro none g ⟨x,e⟩
    exact none ⟨_,(C.correction g x).mpr e⟩
  rintro no ⟨g,hg⟩
  exact no g ⟨0,by rw [map_zero,(C.all g).mp hg,sub_self]⟩

end Comparison
end QIso.Glue.Active
