import Quasigroup.KeySpaceSpan

/-! An ordered basis computed over the recovered field. All operations that depend on the reference realization occur only in the proof. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

def greedy : List D.V → List D.V
  | [] => []
  | x::L =>
    letI := D.table.dec
    let B := greedy L
    if x ∈ hull D B then B else x::B

theorem space (L : List D.V) :
    span K (columns D M (greedy D L)) = span K (columns D M L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [greedy,columns_cons,span_insert,←ih]
    split
    · rename_i h
      exact (sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr
        ((hull_iff D M _ _).mp h))).symm
    · rw [columns_cons,span_insert]

theorem independent (L : List D.V) :
    LinearIndependent K (fun i => M.e ((greedy D L).get i)) := by
  let Good := fun L : List D.V => LinearIndependent K (fun i => M.e (L.get i))
  change Good (greedy D L)
  induction L with
  | nil =>
    rw [greedy]
    unfold Good
    letI : IsEmpty (Fin ([] : List D.V).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact linearIndependent_empty_type
  | cons x L ih =>
    rw [greedy]
    split
    · exact ih
    · rename_i h
      unfold Good
      rw [cons,linearIndependent_fin_cons]
      exact ⟨ih,mt (hull_iff D M _ _).mpr h⟩

def basisList := greedy D D.table.entries
def dim := (basisList D).length

theorem spans : ⊤ ≤ span K (columns D M (basisList D)) := by
  rw [basisList,space]
  intro y _
  obtain ⟨x,rfl⟩ := M.e.surjective y
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (D.table.all x)
  exact subset_span ⟨i,rfl⟩

noncomputable def basis : Module.Basis (Fin (dim D)) K Y :=
  Module.Basis.mk (independent D M _) (spans D M)

theorem basis_eq (i : Fin (dim D)) : basis D M i = M.e ((basisList D).get i) := by
  rw [basis,Module.Basis.coe_mk]
  rfl

include M in
theorem dim_eq : dim D = D.rank := by
  rw [M.rank,finrank_eq_card_basis (basis D M),Fintype.card_fin]

end QIso.KeySpace

