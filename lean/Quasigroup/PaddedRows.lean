import Quasigroup.SimpleBuild

/-! A short row on the full position set. Complete the missing
coordinates by unrestricted factors. This is a mathematical
parametrization, with no enumeration of that product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

namespace System
variable (A : System K strip)

def extend (T : Finset I) (y : Tuple K T) : ∀ i, K i :=
  fun i => if hi : i ∈ T then y ⟨i,hi⟩ else 1

theorem extended (T : Finset I) (y : Tuple K T) : read K T (extend T y) = y :=
  funext fun i => dif_pos i.property

def pad (j : J) := (A.rows j).comap (read K (strip j))

theorem pad_full (full : A.Full) (j : J) : Subdirect (A.pad j) := by
  intro i x
  by_cases hi : i ∈ strip j
  · obtain ⟨y,e⟩ := full j ⟨i,hi⟩ x
    have h : extend (strip j) y.val ∈ A.pad j := by
      rw [pad,mem_comap,extended]
      exact y.property
    exact ⟨⟨_,h⟩,(dif_pos hi).trans e⟩
  have h : Pi.mulSingle i x ∈ A.pad j := by
    have eq : read K (strip j) (Pi.mulSingle i x) = 1 := by
      funext t
      exact Pi.mulSingle_eq_of_ne (show t.val ≠ i from fun a => hi (a ▸ t.property)) x
    rw [pad,mem_comap,eq]
    exact (A.rows j).one_mem
  exact ⟨⟨_,h⟩,Pi.mulSingle_eq_same (M := K) i x⟩

theorem pad_translated (b : Offsets K strip) (x : ∀ i, K i) (j : J) :
    read K (strip j) x ∈ coset (b j) (A.rows j) ↔
      ∃ t : A.pad j, extend (strip j) (b j) * t.val = x := by
  have m : x ∈ coset (extend (strip j) (b j)) (A.pad j) ↔
      read K (strip j) x ∈ coset (b j) (A.rows j) := by
    change (extend (strip j) (b j))⁻¹*x ∈ A.pad j ↔ _
    rw [pad,mem_comap,map_mul,map_inv,extended]
    rfl
  rw [← m,mem_coset]
  exact ⟨fun ⟨t,h,e⟩ => ⟨⟨t,h⟩,e⟩,fun ⟨t,e⟩ => ⟨t.val,t.property,e⟩⟩

theorem one_iff (x : ∀ i, K i) : A.accepts 1 x ↔ A.solution x := by
  apply forall_congr'
  intro j
  change (1 : Tuple K (strip j))⁻¹ * read K (strip j) x ∈ A.rows j ↔ _
  rw [inv_one,one_mul]

end System
end QIso.Glue.Active
