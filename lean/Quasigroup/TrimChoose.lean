import Quasigroup.TrimAxes
import Quasigroup.CliffordRealization

/-! Both branches give honest subgroups. The loss bounds do not assume the order formula for a classical group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
set_option maxHeartbeats 620000

open Clifford.Embedded
variable [Finite K] [Finite X] {N : Type v} [Group N] {f : N →* (X ≃ₗ[K] X)}

theorem choose (i : Function.Injective f) (size : 19 ≤ finrank K X)
    (h : f.range = LinearEquiv.det.ker ∨
      ∃ O : Polar.Model K X, f.range = ⁅isometries O,isometries O⁆) :
    ∃ (A : Axes K X) (S : Section N A.group), Function.Injective S.map ∧
      S.domain.index ≤ Nat.card X ^ 13 ∧ ∀ a : S.domain, A.incl (S.map a) = f a := by
  rcases h with d|⟨O,d⟩
  · obtain ⟨e,S,j,z,w⟩ := slim i d
    exact ⟨.linear e,S,j,z.trans (Nat.pow_le_pow_right Nat.card_pos (by decide)),w⟩
  obtain ⟨U,t,v⟩ := normalize O
  rw [←t] at d
  obtain ⟨C,S,j,z,_,w⟩ := trim U size i d
  exact ⟨.split U v C,S,j,z,w⟩

open Tensor Tensor.Problem
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p}
    {R : Subgroup Q.Marginal} (T : Clifford.Realization R)

structure Choice (T : Clifford.Realization R) where
  A : Axes T.K T.E.U
  S : Section R A.group
  mono : Function.Injective S.map
  fee : S.domain.index ≤ p^(13*(T.degree*T.rank))
  acts : ∀ a : S.domain, A.incl (S.map a) = T.E.aut T.overK a

theorem supply (h : 19 ≤ T.rank) : Nonempty (Choice T) := by
  obtain ⟨A,S,j,z,w⟩ := choose T.faithful_map h T.kind
  rw [T.E.size,←pow_mul,←T.volume,Nat.mul_comm] at z
  exact ⟨⟨A,S,j,z,w⟩⟩

end QIso.Trim

