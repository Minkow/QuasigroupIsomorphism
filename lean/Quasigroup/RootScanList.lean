import Quasigroup.RootScanImage

/-! Enumerate only eligible ordered pairs of split directions. Their count is bounded by the square of the number of split vectors. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))
variable (R : Points D) (listed : Lists D M c O C R)

def generators : List (Equiv.Perm D.V) :=
  let k := symmetric D B
  let τ := twist D B
  let T := (R.product R).filter (fun z => flat D B k z.1 z.2)
  T.map fun z => build D B τ.get z.1.1 z.2.1

theorem count : (generators D B R).length ≤ R.length^2 := by
  rw [generators,List.length_map,sq,←List.length_product]
  exact List.length_filter_le _ _

variable [Nontrivial Y]
include nz t listed

theorem member (g : Equiv.Perm D.V) :
    g ∈ generators D B R ↔ ∃ u v : V (Fin n) K, ∃ f : Flat O.s u v,
      mapRoot D M O C (f.right (O.s.σ c)).aut = g := by
  constructor
  · intro m
    obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨e,k⟩ := List.mem_filter.mp h
    obtain ⟨u,rfl⟩ := (listed a).mp (List.mem_product.mp e).1
    obtain ⟨v,rfl⟩ := (listed b).mp (List.mem_product.mp e).2
    have f := (flat_iff D B M c O C nz t u v).mp k
    exact ⟨u,v,f,(built D B M c O C nz t (M.e.apply_symm_apply _)
      (M.e.apply_symm_apply _) f).symm⟩
  · rintro ⟨u,v,f,rfl⟩
    have m (w : V (Fin n) K) := (listed _).mpr ⟨w,rfl⟩
    exact List.mem_map.mpr ⟨(spot D M c O C u,spot D M c O C v),
      List.mem_filter.mpr ⟨List.mem_product.mpr ⟨m u,m v⟩,(flat_iff D B M c O C nz t u v).mpr f⟩,
      built D B M c O C nz t (M.e.apply_symm_apply _) (M.e.apply_symm_apply _) f⟩

end QIso.RootScan

