import Quasigroup.CyclicFieldChart
import Quasigroup.CyclicFieldLookup

/-! Scalar keys form a field in the original vector coordinates. Addition is inherited, the cyclic vector is one, and reading a graph effects both scalar action and field multiplication. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable {K : Type w} [Field K] {Y : Type v} [AddCommGroup Y] [Module K Y]

namespace Chart
variable (B : Chart G X Y K) (a : X) (U : List X) (full : ∀ z, z ∈ U)
    (gen : groupOf S = ⊤) (cyc : Spans G a)

def key (c : K) : X := B.scalar c a

omit [DecidableEq X] [Fintype X] in
theorem injective (nz : a ≠ 0) : Function.Injective (B.key a) := by
  intro c d h
  apply smul_left_injective K ((map_ne_zero_iff B.e B.e.injective).mpr nz)
  exact (B.apply c a).symm.trans ((congrArg B.e h).trans (B.apply d a))

omit [DecidableEq X] [Fintype X] in
theorem sum (c d : K) : B.key a (c+d) = B.key a c + B.key a d := by
  apply B.e.injective
  simp only [key,map_add,B.apply,add_smul]

omit [DecidableEq X] [Fintype X] in
theorem unit : B.key a 1 = a := by
  apply B.e.injective
  rw [key,B.apply,one_smul]

include full gen cyc

theorem range :
    y ∈ scalars S a U ↔ ∃ c : K, B.key a c = y := by
  rw [scalar_iff]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨c,t⟩ := B.onto _ (equivariant S a y gen cyc ok)
    exact ⟨c,(DFunLike.congr_fun t.symm a).trans (start S a y gen cyc ok)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨full _,accepted S a (B.scalar c) (B.law c)⟩

theorem action (c : K) (z : X) :
    B.e (value (records S a U) (B.key a c) z) = c • B.e z := by
  rw [key,endo S a U gen cyc (B.scalar c) (B.law c) (full _) z,B.apply]

theorem product (c d : K) :
    value (records S a U) (B.key a c) (B.key a d) = B.key a (c*d) := by
  apply B.e.injective
  rw [B.action S a U full gen cyc,key,key,B.apply,B.apply,mul_smul]

end Chart
end QIso.CyclicField

