import Quasigroup.FormScanTrial
import Quasigroup.FormScanEncode

/-! A regular invariant pairing suffices for success. One true seed is the functional obtained by fixing the first vector at the cyclic generator. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField KeySpace
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)

theorem hits (gen : groupOf S = ⊤) (span : Spans G D.unit) {Z : Y → Y → K}
    (h : Regular ρ Z) :
    ∃ a ∈ tuples D, read (trial S D a) = encode D M Z := by
  let f : Y →ₗ[K] K :=
    ⟨⟨Z (M.e D.unit),h.right _⟩,fun c y => h.scale c _ y⟩
  obtain ⟨a,m,t⟩ := realizes D M f
  exact ⟨a,m,trial_eq S D gen span _ (valid S D M Z h) a t⟩

include M in
theorem exists_table (gen : groupOf S = ⊤) (span : Spans G D.unit) {Z : Y → Y → K}
    (h : Regular ρ Z) : ∃ C, search S D = some C := by
  obtain ⟨a,m,t⟩ := hits S D M gen span h
  exact succeeds S D m (t.symm ▸ valid S D M Z h)

include M in
theorem cyclic (s : letI := DistribMulAction.compHom Y ρ
    Simple G Y) : Spans G D.unit := by
  letI := DistribMulAction.compHom Y ρ
  intro U st i z
  have hn := (map_ne_zero_iff M.e M.e.injective).mpr (unit_ne D M)
  have sub (g : G) (y : Y) (h : y ∈ U.map M.e.toAddMonoidHom) :
      g • y ∈ U.map M.e.toAddMonoidHom := by
    obtain ⟨v,m,rfl⟩ := h
    exact ⟨g • v,st g v m,M.equivariant g v⟩
  obtain ⟨w,t,e⟩ := s _ hn _ sub ⟨D.unit,i,rfl⟩ (M.e z)
  exact M.e.injective e ▸ t

end QIso.FormScan

