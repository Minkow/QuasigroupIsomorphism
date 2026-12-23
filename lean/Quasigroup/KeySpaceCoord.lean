import Quasigroup.KeySpaceWords

/-! Encode and decode coordinates by a table with one tuple for each vector. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

def value (a : Tuple D) := ∑ i, D.mul (a i) ((basisList D).get i)

def coord (x : D.V) : Tuple D :=
  letI := D.table.dec
  ((tuples D).find? (fun a => decide (value D a = x))).getD 0

theorem value_eq (b : Fin (dim D) → K) :
    M.e (value D (M.code ∘ b)) = (basis D M).equivFun.symm b := by
  simp only [value,map_sum,Function.comp_apply,M.acts,
    Module.Basis.equivFun_symm_apply,basis_eq]

theorem coord_eq (x : D.V) :
    coord D x = M.code ∘ (basis D M).equivFun (M.e x) := by
  letI := D.table.dec
  let b := (basis D M).equivFun (M.e x)
  have m : M.code ∘ b ∈ tuples D := (key_words D M _).mpr ⟨_,rfl⟩
  have v : value D (M.code ∘ b) = x := M.e.injective (by
    rw [value_eq]; exact (basis D M).equivFun.symm_apply_apply _)
  obtain ⟨a,h⟩ : ∃ a, (tuples D).find? (fun c => decide (value D c = x)) = some a := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨M.code ∘ b,m,decide_eq_true v⟩)
  have u := (key_words D M a).mp (List.mem_of_find?_eq_some h)
  obtain ⟨c,rfl⟩ := u
  have w : value D (M.code ∘ c) = x := by
    simpa only [decide_eq_true_eq] using List.find?_some h
  have eq : (basis D M).equivFun.symm c = M.e x := by rw [←value_eq,w]
  unfold coord
  rw [h,←eq,LinearEquiv.apply_symm_apply]
  rfl

end QIso.KeySpace

