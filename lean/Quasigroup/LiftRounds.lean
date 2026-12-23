import Quasigroup.DescribeRows

/-! Uniform convergence and recovery of actual common lifts over
every base map. The round count uses logarithms of the sizes of
the groups of representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Extension
open Subgroup Diagonal Equiv
universe u v w t s r
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} (D : Extension T π)

open Consistency
variable {J : Type w} {U : J → Type r} [∀ j, Group (U j)] [∀ i, IsSimpleGroup (T i)]
    (B : Tests π J) (P : Diagonal.Rows T U) (g : H)

variable {D B P g} (cover : D.Describes B P g)

omit [∀ i, IsSimpleGroup (T i)] in
include cover in
theorem Describes.fixed {n : ℕ}
    (stable : stage (D.relation B g) (n+1) = stage (D.relation B g) n) :
    stage P.initial (n+1) = stage P.initial n := by
  funext i j a b
  obtain ⟨x,hx⟩ := eval_surj T i a
  obtain ⟨y,hy⟩ := eval_surj T j b
  change x i = a at hx
  change y j = b at hy
  subst a b
  apply propext
  rw [← cover.round,← cover.round,stable]

variable [Fintype I] [Nonempty J]

include cover in
theorem Describes.result {n : ℕ}
    (stable : stage (D.relation B g) (n+1) = stage (D.relation B g) n) :
    (∃ h, π h = π g ∧ ∀ j, B.ok h j) ↔ ∀ i, ∃ a, stage (D.relation B g) n i i a a := by
  have solve := P.network.solved n (cover.fixed stable)
  constructor
  · rintro ⟨h,e,ok⟩ i
    obtain ⟨x,rfl⟩ := (D.adjust _ _).mp e.symm
    have sol := (P.row_iff x).mp ((cover.all x).mp ok)
    exact ⟨_,(cover.round n i i x x).mpr (survives sol n i i)⟩
  intro r
  have diagonals (i : I) : ∃ a, stage P.initial n i i a a := by
    obtain ⟨u,hu⟩ := r i
    obtain ⟨x,rfl⟩ := (D.adjust g u).mp (D.base_at B hu).1
    exact ⟨x i,(cover.round _ _ _ x x).mp hu⟩
  obtain ⟨x,hx⟩ := solve.mpr diagonals
  exact ⟨_,by rw [map_mul,D.projected,mul_one],(cover.all x).mpr ((P.row_iff _).mpr hx)⟩

variable (D B) [Fintype H]

theorem simultaneous (na : ∀ i, Nonabelian (T i))
    (described : ∀ h, ∃ P : Diagonal.Rows T U, D.Describes B P h) :
    ∃ n ≤ (Fintype.card I)^4 * (Nat.log 2 ((Fintype.card H)^3)+1),
      ∀ g, (∃ h, π h = π g ∧ ∀ j, B.ok h j) ↔ ∀ i, ∃ a, stage (D.relation B g) n i i a a := by
  letI := D.onPositions na
  obtain ⟨n,hn,fixed⟩ := (D.ternary B na).rounds
  rw [← pow_succ'] at hn
  exact ⟨n,hn,fun g => (described g).choose_spec.result (fixed g)⟩

end QIso.Glue.Active.Extension
