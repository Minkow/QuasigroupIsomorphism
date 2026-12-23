import Quasigroup.WittGreedy
import Quasigroup.WittChart

/-! A deterministic first-success scan of ordered pairs in each successive perpendicular complement. There is no backtracking. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} {n : ℕ}
set_option maxHeartbeats 480000


variable (O) [Finite X]

def inspect (z : X × X) : Option (Pair O) :=
  if e : O.B z.1 z.1 = 0 ∧ O.B z.2 z.2 = 0 ∧ O.B z.2 z.1 = 1 ∧
      O.q z.1 = 0 ∧ O.q z.2 = 0 then
    some ⟨z.1,z.2,e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩
  else none

def pairs (X : Type v) [Finite X] : List (X × X) :=
  letI := Fintype.ofFinite X
  Finset.univ.toList

def first := (pairs X).findSome? (inspect O)

theorem first_exists (r : Nonempty (Pair O)) : ∃ P, first O = some P := by
  obtain ⟨P⟩ := r
  cases h : first O with
  | some P => exact ⟨_,rfl⟩
  | none =>
    letI := Fintype.ofFinite X
    have u : (P.u,P.v) ∈ pairs X := Finset.mem_toList.mpr (Finset.mem_univ _)
    have e := List.findSome?_eq_none_iff.mp h _ u
    simp [inspect,P.uu,P.vv,P.vu,P.qu,P.qv] at e

theorem first_ok (r : Room O (n+1)) : ∃ P, first O = some P := by
  letI : FiniteDimensional K X := Module.Finite.of_finite
  exact first_exists O r.pair

def peel (n : ℕ) {X : Type v} [AddCommGroup X] [Module K X] [Finite X] (O : Model K X) : Option (Chart O n) :=
  match n with
  | 0 => some (blank O)
  | l + 1 => (first O).bind fun P => (peel l P.residual).map (step P)

theorem peel_ok (r : Room O n) : ∃ C, peel n O = some C := by
  induction n generalizing X with
  | zero => exact ⟨blank O,rfl⟩
  | succ l ih =>
    letI : FiniteDimensional K X := Module.Finite.of_finite
    obtain ⟨P,h⟩ := first_ok O r
    obtain ⟨C,t⟩ := ih P.residual (P.room r)
    exact ⟨step P C,by simp [peel,h,t]⟩

end QIso.Polar

