import Quasigroup.QuotientScanProduct

/-! Form the computable projection on the subgroup given by the returned generators. Equality with the abstract kernel is proved in the original ambient group. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
open PrimeCuts Isolation
variable {I : Type u} [Fintype I] (D : I → Input G) 
    (R : ∀ i, Output (D i).X (D i).p l) 
    (E : ∀ i, (D i).Answer l)
    (ok : ∀ i, Valid (D i).p (D i).d l (R i) (E i))
variable (O : Deck I) (J : Subgroup G)

def Allowed (D : I → Input G) (l : ℕ) (J : Subgroup G) :=
  ∀ i, J ≤ (domain (D i).p l (D i).X).comap (D i).view

omit [Fintype I] in
theorem allowed (sub : J ≤ Isolation.joint (projections D E)) : Allowed D l J := by
  intro i x h
  exact (E i).below_first (Subgroup.mem_iInf.mp (sub h) i)

def part (l : ℕ) (k : Allowed D l J) (i : I) :
    J →* (domain (D i).p l (D i).X) :=
  ((D i).view.comp J.subtype).codRestrict _ (fun x => k i x.property)

def together (k : Allowed D l J) : Data J :=
  Data.pack (fun i => (R i).data.before (part D J l k i)) O.entries

include ok
theorem bounds (k : Allowed D l J) :
    let Y := together D R O J k
    Y.points.length ≤ ∑ i, (D i).d ∧ Nat.card Y.X ≤ PrimeCuts.volume D := by
  have h := sizes D R E ok
  let T := fun i => (R i).data.before (part D J l k i)
  exact ⟨(Data.packed_len_le T O.entries O.once).trans h.1,
    (Data.packed_deg_le T O.entries O.once).trans h.2⟩

omit [Fintype I] in
theorem detects (k : Allowed D l J) (x : J) :
    (together D R O J k).view x = 1 ↔ x.val ∈ actual D E := by
  rw [together,Data.packed,actual,PrimeCuts.map,Isolation.flat_kernel,
    ambient_kernel,Subgroup.mem_iInf]
  exact ⟨fun h i => ((ok i).detects _).mp (h i (O.all i)),
    fun t i _ => ((ok i).detects (part D J l k i x)).mpr (t i)⟩

omit [Fintype I] in
theorem exact_kernel (k : Allowed D l J) (e : J = Isolation.joint (projections D E)) :
    (together D R O J k).view.ker.map J.subtype = actual D E := by
  apply le_antisymm
  · rintro _ ⟨x,t,rfl⟩
    exact (detects D R E ok O J k x).mp (MonoidHom.mem_ker.mp t)
  intro x h
  have j : x ∈ J := e.symm ▸ (Subgroup.map_subtype_le _ h)
  exact ⟨⟨x,j⟩,MonoidHom.mem_ker.mpr ((detects D R E ok O J k _).mpr h),rfl⟩

end QIso.QuotientScan

