import Quasigroup.CrossRows

/-! Empty or complete answer for a cross-table comparison once the
graph tests and one residual linear cocycle have been solved. -/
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

namespace Comparison
variable {U : Laws N L} (C : Comparison U) (S : Slots N p)
    [DecidableEq I] [DecidableEq J] (a : ℕ)

theorem finish (r : G) (first : U.err r - C.target ∈ Laws.Clear L a) (b : B) :
    (∃ g, π g = b ∧ ∀ j, C.allowed g j) ↔
    ∃ t : U.answer S a, π r*t.val = b ∧
      U.value S a t = U.residualTarget S a r C.target first := by
  constructor
  · rintro ⟨g,hg,ok⟩
    have sol := (C.fiber (r*(r⁻¹*g))).mp ⟨g,by rw [mul_inv_cancel_left],ok⟩
    obtain ⟨t,ht,h⟩ := (U.remainder S a r C.target first _).mp sol
    exact ⟨t,by rw [← ht,← map_mul,mul_inv_cancel_left,hg],h⟩
  rintro ⟨t,ht,h⟩
  have e := (U.remainder S a r C.target first (U.choose S a t)).mpr ⟨t,U.chosen S a t,h⟩
  obtain ⟨g,hg,ok⟩ := (C.fiber _).mpr e
  exact ⟨g,by rw [hg,map_mul,U.chosen,ht],ok⟩

variable [FiniteDimensional (ZMod p) (Space L.D)]

theorem necessary (g : G) (ok : ∀ j, C.allowed g j) : U.compares S g 0 C.target a := by
  rw [U.detected,map_zero,add_zero,(C.all g).mp ok,sub_self]
  exact (Laws.Clear L a).zero_mem

theorem reject (none : ¬∃ r, U.compares S r 0 C.target a) :
    ¬∃ g, ∀ j, C.allowed g j := by
  rintro ⟨g,h⟩
  exact none ⟨_,C.necessary S a g h⟩

theorem residual (r : G) (ok : U.compares S r 0 C.target a) :
    ∃ w : Laws.Rest L a, ∀ b : B, (∃ g, π g = b ∧ ∀ j, C.allowed g j) ↔
    ∃ t : U.answer S a, π r*t.val = b ∧ U.value S a t = w := by
  rw [U.detected,map_zero,add_zero] at ok
  exact ⟨_,C.finish S a r ok⟩

theorem solutions (r : G) (ok : U.compares S r 0 C.target a) :
    ∃ w : Laws.Rest L a, ∀ g : G, (∀ j, C.allowed g j) ↔
      ∃ t : U.answer S a, U.value S a t = w ∧
      ∃ x, L.boundary x = U.err (r * U.choose S a t) - C.target ∧
        N.shift x * (r * U.choose S a t) = g := by
  obtain ⟨w,e⟩ := C.residual S a r ok
  refine ⟨w,fun g => ?_⟩
  constructor
  · intro yes
    obtain ⟨t,ht,z⟩ := (e (π g)).mp ⟨g,rfl,yes⟩
    obtain ⟨x,eq⟩ := N.fiber g (r*U.choose S a t) (by rw [map_mul,U.chosen,ht])
    exact ⟨t,z,x,(C.correction _ _).mp (eq ▸ yes),eq.symm⟩
  rintro ⟨t,_,x,hx,rfl⟩
  exact (C.correction _ _).mpr hx

end Comparison
end QIso.Glue.Active
