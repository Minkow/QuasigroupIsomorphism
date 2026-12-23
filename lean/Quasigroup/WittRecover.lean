import Quasigroup.WittExistence
import Quasigroup.WittSearch

/-! Recover a split part without supplying a Witt index, a singular subspace, or an isometry to a reference space. The omitted part has dimension at most four. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} {n : ℕ}
set_option maxHeartbeats 480000


variable [Finite X] [Finite K]

omit [Finite K] in
theorem Pair.rank (P : Pair O) :
    finrank K X = 2 + finrank K P.part.rest := by
  letI : FiniteDimensional K X := Module.Finite.of_finite
  rw [←P.part.split.finrank_eq,finrank_prod,finrank_prod,finrank_self]

theorem enough (O : Model K X) (h : n ≤ (finrank K X - 3)/2) :
    ∃ C, peel n O = some C := by
  induction n generalizing X with
  | zero => exact ⟨blank O,rfl⟩
  | succ l ih =>
    letI : FiniteDimensional K X := Module.Finite.of_finite
    obtain ⟨P,u⟩ := first_exists O (O.pair (by omega))
    rw [P.rank] at h
    obtain ⟨C,t⟩ := ih P.residual (by omega)
    exact ⟨step P C,by simp [peel,u,t]⟩

def depth (K X : Type v) [Field K] [AddCommGroup X] [Module K X] :=
  (finrank K X - 3) / 2

def recover (O : Model K X) : Chart O (depth K X) :=
  (peel (depth K X) O).get (by
    obtain ⟨C,t⟩ := enough (n := depth K X) O le_rfl
    rw [t]
    rfl)

theorem recovered (O : Model K X) : peel (depth K X) O = some (recover O) :=
  (Option.some_get _).symm

omit [Finite K] [Finite X] in
theorem Chart.rank (C : Chart O n) : finrank K X = 2*n + finrank K C.W := by
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  rw [C.b.finrank_eq,finrank_prod,finrank_prod,finrank_pi,C.size,two_mul]

omit [Finite K] [Finite X] in
theorem Chart.few (C : Chart O (depth K X)) : finrank K C.W ≤ 4 := by
  have h := C.rank
  unfold depth at h
  omega

end QIso.Polar

