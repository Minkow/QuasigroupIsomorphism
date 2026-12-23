import Quasigroup.ProjectiveModel

/-! Parametrizing the interior points of a fixed line. Only the line
incidence fields of the coordinate model are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene.Model
open Finset Submodule
universe u v w
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P : Finset X} {K : Type v} [DivisionRing K]
    {V : Type w} [AddCommGroup V] [Module K V]
    (F : D.Model P K V) {a b c d : R.Code h r}

theorem single (ha : D.InFlat P a) (hb : D.InFlat P b) :
    D.joint.Has {a} b ↔ ∃ k : K, k • F.f a = F.f b := by
  have e := F.line a a b ha ha hb
  rw [insert_eq_of_mem (mem_singleton_self _),Set.insert_eq_of_mem
    (Set.mem_singleton (F.f a)),mem_span_singleton] at e
  exact e

theorem coefficients (ha : D.InFlat P a) (hb : D.InFlat P b) (ab : D.joint.Apart ∅ a b)
    {u v s t : K} (eq : u • F.f a + v • F.f b = s • F.f a + t • F.f b) :
    u = s ∧ v = t := by
  have step : (v-t) • F.f b = (s-u) • F.f a := by
    rw [sub_smul,sub_smul]
    have h := congrArg (fun z => z - u • F.f a - t • F.f b) eq
    dsimp at h
    convert h using 1 <;> abel
  by_cases e : v = t
  · rw [e] at eq
    exact ⟨smul_left_injective K (F.nz _ ha) (add_right_cancel eq),e⟩
  have ne := sub_ne_zero.mpr e
  exact (ab.right ((F.single ha hb).mpr
    ⟨(v-t)⁻¹ * (s-u),by rw [mul_smul,← step,inv_smul_smul₀ ne]⟩)).elim

theorem along (ha : D.InFlat P a) (hb : D.InFlat P b) (ab : D.joint.Apart ∅ a b)
    (k : K) (hk : k ≠ 0) :
    ∃ c, D.InFlat P c ∧ D.joint.Interior ∅ a b c ∧
      ∃ t : K, t ≠ 0 ∧ t • F.f c = F.f a + k • F.f b := by
  have nz : F.f a + k • F.f b ≠ 0 := by
    intro he
    have e := F.coefficients ha hb ab (u := 1) (v := k) (s := 0) (t := 0) (by simpa)
    exact hk e.2
  obtain ⟨c,hc,t,eq⟩ := F.covers _ nz
  have tn : t ≠ 0 := fun g => nz (eq.symm.trans (by rw [g,zero_smul]))
  refine ⟨c,hc,⟨?_,?_,?_⟩,t,tn,eq⟩
  · apply (F.line a b c ha hb hc).mpr
    rw [← Submodule.smul_mem_iff _ tn,eq]
    exact mem_span_pair.mpr ⟨1,k,by rw [one_smul]⟩
  · intro h
    obtain ⟨u,hu⟩ := (F.single ha hc).mp h
    exact hk (F.coefficients ha hb ab (u := 1) (v := k) (s := t*u) (t := 0)
      (by rw [zero_smul,add_zero,mul_smul,hu,eq,one_smul])).2
  · intro h
    obtain ⟨u,hu⟩ := (F.single hb hc).mp h
    exact one_ne_zero (F.coefficients ha hb ab (u := 1) (v := k) (s := 0) (t := t*u)
      (by rw [zero_smul,zero_add,mul_smul,hu,eq,one_smul])).1

theorem distinguish (ha : D.InFlat P a) (hb : D.InFlat P b) (ab : D.joint.Apart ∅ a b)
    (hc : D.InFlat P c) (hd : D.InFlat P d)
    {k l t u : K} (tn : t ≠ 0)
    (eq : t • F.f c = F.f a + k • F.f b) (eq' : u • F.f d = F.f a + l • F.f b)
    (same : D.joint.Link ∅ c d) : k = l := by
  obtain ⟨w,hw⟩ := (F.single hc hd).mp same.xy
  let q := u * w * t⁻¹
  have e : q • (F.f a + k • F.f b) = F.f a + l • F.f b := by
    rw [← eq,← eq']
    unfold q
    rw [mul_smul,inv_smul_smul₀ tn,mul_smul,hw]
  rw [smul_add,← mul_smul] at e
  obtain ⟨one,other⟩ := F.coefficients ha hb ab (u := q) (v := q*k)
    (s := 1) (t := l) (by rw [one_smul]; exact e)
  rwa [one,one_mul] at other

end QIso.Geometry.Rank.Scene.Model
