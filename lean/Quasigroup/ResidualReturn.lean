import Quasigroup.ResidualAction

/-! Exact return through both target shifts. The statement holds
separately over every base value, including ones with no legal lift. -/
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
namespace Laws
variable (U : Laws N L) (S : Slots N p) [DecidableEq I] [DecidableEq J] (a : ℕ)

def residualTarget (r : G) (w : Space L.D) (hr : U.err r - w ∈ Clear L a) : Rest L a :=
  cls _ _ (U.reset r w) (U.reset_clean S a r w hr)

theorem remainder (r : G) (w : Space L.D) (hr : U.err r - w ∈ Clear L a) (g : G) :
    (Image L).mkQ (U.err (r*g)) = (Image L).mkQ w ↔
    ∃ b : U.answer S a, π g = b.val ∧ U.value S a b = U.residualTarget S a r w hr := by
  have exactness (b : U.answer S a) (e : π g = b.val) :
      U.value S a b = U.residualTarget S a r w hr ↔
      (Image L).mkQ (U.err (r*g)) = (Image L).mkQ w := by
    rw [Subtype.ext_iff,U.value_at S a b e,U.reset_class r g w]
    rfl
  constructor
  · intro h
    have mem : π g ∈ U.answer S a :=
      (U.preimage S a r w hr g).mp (contained ((Submodule.Quotient.eq _).mp h))
    exact ⟨⟨_,mem⟩,rfl,(exactness _ rfl).mpr h⟩
  rintro ⟨b,e,h⟩
  exact (exactness b e).mp h

def initial (u : G) := -(U.onD u⁻¹ (U.err u))

theorem finish (u r : G) (first : U.err r - U.initial u ∈ Clear L a) (b : B) :
    (∃ g, π g = b ∧ ∀ j, U.ok g j) ↔
    ∃ t : U.answer S a, π (u*r)*t.val = b ∧
      U.value S a t = U.residualTarget S a r (U.initial u) first := by
  constructor
  · rintro ⟨g,hg,ok⟩
    let x := (u*r)⁻¹ * g
    have eq : u*(r*x) = g := by unfold x; rw [← mul_assoc,mul_inv_cancel_left]
    have sol := (U.base_test u (r*x)).mp ⟨g,by rw [eq],ok⟩
    obtain ⟨t,ht,h⟩ := (U.remainder S a r (U.initial u) first x).mp sol
    exact ⟨t,by rw [← ht,← map_mul,mul_assoc,eq,hg],h⟩
  rintro ⟨t,ht,h⟩
  have e := (U.remainder S a r (U.initial u) first (U.choose S a t)).mpr ⟨t,U.chosen S a t,h⟩
  obtain ⟨g,hg,ok⟩ := (U.base_test u (r*U.choose S a t)).mpr e
  exact ⟨g,by rw [hg,← mul_assoc,map_mul,U.chosen,ht],ok⟩

theorem detected_necessary [FiniteDimensional (ZMod p) (Space L.D)] (u g : G)
    (ok : ∀ j, U.ok (u*g) j) : U.compares S g 0 (U.initial u) a := by
  rw [U.detected,map_zero,add_zero]
  have h := (U.base_test u g).mp ⟨u*g,rfl,ok⟩
  exact contained ((Submodule.Quotient.eq _).mp h)

theorem no_graph [FiniteDimensional (ZMod p) (Space L.D)] (u : G)
    (none : ¬∃ r, U.compares S r 0 (U.initial u) a) : ¬∃ g, ∀ j, U.ok g j := by
  rintro ⟨g,h⟩
  exact none ⟨_,U.detected_necessary S a u (u⁻¹*g) (by rw [mul_inv_cancel_left]; exact h)⟩

theorem from_graph [FiniteDimensional (ZMod p) (Space L.D)] (u r : G)
    (ok : U.compares S r 0 (U.initial u) a) :
    ∃ w : Rest L a, ∀ b : B, (∃ g, π g = b ∧ ∀ j, U.ok g j) ↔
    ∃ t : U.answer S a, π (u*r)*t.val = b ∧ U.value S a t = w := by
  rw [U.detected,map_zero,add_zero] at ok
  exact ⟨_,U.finish S a u r ok⟩

end Laws
end QIso.Glue.Active
