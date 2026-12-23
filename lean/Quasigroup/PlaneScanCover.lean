import Quasigroup.PlaneScanAppend

/-! Both directions of the recursion on the direction table, including surjectivity under the normalization of the new pair. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}
variable {D B U M c O j L} {x y : Z} (g : Good O x y)
variable (C : Polar.Chart g.norm.residual n) (h : View D B M c O j L)

theorem unpack (w : V (Option C.I) K) :
    ∃ a b : K, ∃ v : V C.I K, Polar.insert (a * O.B y x,b) v = w := by
  refine ⟨w.1 none / O.B y x,w.2 none,
    (fun i => w.1 (some i),fun i => w.2 (some i)),?_⟩
  rw [div_mul_cancel₀ _ g.xy]
  exact Prod.ext (funext fun i => by cases i <;> rfl) (funext fun i => by cases i <;> rfl)

include h
theorem cover {R : Points D} (t : Exact D M c g.norm.residual (down j g) C R) :
    Exact D M c O j (Polar.step g.norm C) (appendPair D B (j x) (j y) R) := by
  intro z
  constructor
  · intro m
    obtain ⟨r,n,w⟩ := List.mem_flatMap.mp m
    obtain ⟨s,u,d⟩ := List.mem_flatMap.mp w
    obtain ⟨q,l,rfl⟩ := List.mem_map.mp d
    obtain ⟨a,rfl⟩ := (M.all _).mp n
    obtain ⟨b,rfl⟩ := (M.all _).mp u
    obtain ⟨v,rfl⟩ := (t _).mp l
    exact ⟨_,(append_eq g C h a b v).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨a,b,v,rfl⟩ := unpack g C w
    exact List.mem_flatMap.mpr ⟨M.code a,M.mem _,List.mem_flatMap.mpr
      ⟨M.code b,M.mem _,List.mem_map.mpr
        ⟨_,(t _).mpr ⟨v,rfl⟩,append_eq g C h a b v⟩⟩⟩

end QIso.PlaneScan

