import Quasigroup.CyclicFieldModel

/-! Subspace arithmetic in the decoded field. Enumerate distinct partial sums after each column, so a redundant generating list cannot cause a blowup. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

def hull : List D.V → Finset D.V
  | [] => {0}
  | y::L =>
    letI := D.table.dec
    let H := hull L
    D.keys.toFinset.biUnion (fun c => H.image fun z => D.mul c y + z)

def columns (L : List D.V) := Set.range (fun i => M.e (L.get i))

theorem cons (x : D.V) (L : List D.V) :
    (fun i => M.e ((x::L).get i)) =
      Fin.cons (M.e x) (fun i => M.e (L.get i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem columns_cons (x : D.V) (L : List D.V) :
    columns D M (x::L) = insert (M.e x) (columns D M L) := by
  rw [columns,cons,Fin.range_cons]
  rfl

theorem hull_iff (L : List D.V) (x : D.V) :
    x ∈ hull D L ↔ M.e x ∈ span K (columns D M L) := by
  induction L generalizing x with
  | nil =>
    simp [hull,columns,map_eq_zero_iff _ M.e.injective]
  | cons y L ih =>
    rw [columns_cons,Submodule.mem_span_insert]
    simp only [hull,Finset.mem_biUnion,List.mem_toFinset,Finset.mem_image]
    constructor
    · rintro ⟨c,h,z,k,rfl⟩
      obtain ⟨a,rfl⟩ := (M.all _).mp h
      exact ⟨a,M.e z,(ih _).mp k,by rw [map_add,M.acts]⟩
    · rintro ⟨c,z,h,m⟩
      obtain ⟨v,rfl⟩ := M.e.surjective z
      exact ⟨M.code c,(M.all _).mpr ⟨c,rfl⟩,v,(ih _).mpr h,
        M.e.injective (by rw [map_add,M.acts]; exact m.symm)⟩

end QIso.KeySpace

