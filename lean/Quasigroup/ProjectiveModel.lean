import Quasigroup.CoordinateRank

/-! The precise conclusion needed from projective coordinatization.
No rank-preservation field is included. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Module Submodule
universe u v w
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P : Finset X} {K : Type v} [DivisionRing K]
    {V : Type w} [AddCommGroup V] [Module K V]

structure Model (D : R.Scene h r n) (P : Finset X) (K : Type v) [DivisionRing K]
    (V : Type w) [AddCommGroup V] [Module K V] where
  f : R.Code h r → V
  nz : ∀ a, D.InFlat P a → f a ≠ 0
  covers : ∀ x : V, x ≠ 0 → ∃ a, D.InFlat P a ∧ ∃ k : K, k • f a = x
  line : ∀ a b c, D.InFlat P a → D.InFlat P b → D.InFlat P c →
    (D.joint.Has {a,b} c ↔ f c ∈ Submodule.span K ({f a,f b} : Set V))

namespace Model
variable (F : D.Model P K V) {I : Finset (R.Code h r)} {a b c : R.Code h r} {x y : V}

theorem reflect (left : D.InFlat P a) (right : D.InFlat P b)
    (ca : D.joint.Has I a) (cb : D.joint.Has I b) (cc : D.InFlat P c)
    (e : F.f c ∈ Submodule.span K ({F.f a,F.f b} : Set V)) : D.joint.Has I c :=
  ((F.line a b c left right cc).mpr e).replace (by simpa [Spans] using And.intro ca cb)

def Known (I : Finset (R.Code h r)) (x : V) :=
  x = 0 ∨ ∃ a, D.InFlat P a ∧ D.joint.Has I a ∧ ∃ k : K, k • F.f a = x

theorem scale (hx : F.Known I x) (k : K) : F.Known I (k • x) := by
  rcases hx with rfl|⟨a,ha,ca,t,rfl⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨a,ha,ca,k*t,mul_smul _ _ _⟩

theorem plus (hx : F.Known I x) (hy : F.Known I y) : F.Known I (x+y) := by
  by_cases e : x+y = 0
  · exact Or.inl e
  obtain ⟨c,hc,k,hk⟩ := F.covers _ e
  have kn : k ≠ 0 := fun eq => e (hk.symm.trans (by rw [eq,zero_smul]))
  rcases hx with rfl|⟨a,ha,ca,t,ht⟩
  · rwa [zero_add]
  rcases hy with rfl|⟨b,hb,cb,u,hu⟩
  · rw [add_zero]
    exact Or.inr ⟨a,ha,ca,t,ht⟩
  refine Or.inr ⟨c,hc,F.reflect ha hb ca cb hc ?_,k,hk⟩
  rw [← Submodule.smul_mem_iff _ kn,hk,← ht,← hu]
  exact mem_span_pair.mpr ⟨t,u,rfl⟩

theorem known (points : ∀ c ∈ I, D.InFlat P c) (hx : x ∈ coord K F.f I) :
    F.Known I x := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,h,rfl⟩ := hv
    exact Or.inr ⟨a,points _ h,D.joint.member h,1,one_smul _ _⟩
  | zero => exact Or.inl rfl
  | add x y _ _ h k => exact F.plus h k
  | smul k x _ h => exact F.scale h k

theorem dependence (points : ∀ c ∈ I, D.InFlat P c) (hc : D.InFlat P c)
    (hx : F.f c ∈ coord K F.f I) : D.joint.Has I c := by
  rcases F.known points hx with bad|⟨a,ha,ca,k,e⟩
  · exact (F.nz _ hc bad).elim
  exact F.reflect ha ha ca ca hc (mem_span_pair.mpr
    ⟨k,0,by rw [zero_smul,add_zero,e]⟩)

variable [FiniteDimensional K V]
theorem rank (small : P.card ≤ r) (points : ∀ c ∈ I, D.InFlat P c) :
    finrank K (coord K F.f I) = D.joint.r I := by
  apply D.ranks_match (Q := linearRank K F.f) small _ _ points
  · intro a b c ha hb hc h
    exact (linear_pair K F.f).mpr ((F.line _ _ _ ha hb hc).mp h)
  · intro J on c hc h
    exact F.dependence on hc ((linear_has K F.f).mp h)

theorem span_test (small : P.card ≤ r) (points : ∀ c ∈ I, D.InFlat P c) (hc : D.InFlat P c) :
    D.joint.Has I c ↔ F.f c ∈ coord K F.f I := by
  rw [← linear_has,Has,Has]
  have both : ∀ x ∈ insert c I, D.InFlat P x := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact hc
    · exact points _ h
  exact (show _ ↔ _ from by
    change _ ↔ finrank K (coord K F.f (insert c I)) = finrank K (coord K F.f I)
    rw [F.rank small both,F.rank small points])

end Model
end QIso.Geometry.Rank.Scene
