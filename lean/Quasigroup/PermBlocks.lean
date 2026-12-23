import Quasigroup.WeightProjections
import Mathlib.GroupTheory.GroupAction.Primitive

/-!
# One partition argument for both intransitive and imprimitive groups

A point records the translates of a block that contain it. The empty
record joins all points outside their union. Every nontrivial block
therefore yields an equivariant quotient of intermediate size.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Factors
open Equiv MulAction Overlap
universe u
variable {α : Type u} {J : Subgroup (Perm α)}

def record (J : Subgroup (Perm α)) (B : Set α) (x : α) := {g : J | x ∈ g • B}

theorem same_record (B : Set α) (g : J) (x y : α) (h : record J B x = record J B y) :
    record J B (g • x) = record J B (g • y) := by
  ext t
  have he := Set.ext_iff.mp h (g⁻¹*t)
  change x ∈ (g⁻¹*t) • B ↔ y ∈ (g⁻¹*t) • B at he
  change g • x ∈ t • B ↔ g • y ∈ t • B
  simpa only [mul_smul,Set.mem_smul_set_iff_inv_smul_mem,inv_inv] using he

def recordSystem (J : Subgroup (Perm α)) (B : Set α) :
    Blocks J.subtype (Quotient (Setoid.ker (record J B))) where
  q := Quotient.mk _
  onto := Quotient.mk_surjective
  act := {
    toFun g := Quotient.congr g.val (fun x y => by
      refine ⟨same_record B g x y,fun h => ?_⟩
      simpa only [inv_smul_smul] using same_record B g⁻¹ (g • x) (g • y) h)
    map_one' := Equiv.ext fun a => Quotient.inductionOn a fun _ => rfl
    map_mul' _ _ := Equiv.ext fun a => Quotient.inductionOn a fun _ => rfl
  }
  equiv _ _ := rfl

theorem within_record {B : Set α} (hb : IsBlock J B) {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    record J B x = record J B y := by
  ext g
  change x ∈ g • B ↔ y ∈ g • B
  by_cases e : g • B = (1 : J) • B
  · rw [e,one_smul]
    exact iff_of_true hx hy
  · have d := hb e
    rw [one_smul] at d
    exact iff_of_false (fun h => Set.disjoint_left.mp d h hx)
      (fun h => Set.disjoint_left.mp d h hy)

theorem partition_of_block [Fintype α] {B : Set α}
    (hb : IsBlock J B) (nt : ¬ IsTrivialBlock B) :
    ∃ (β : Type u) (_ : Fintype β) (_ : Blocks J.subtype β),
      1 < Fintype.card β ∧ Fintype.card β < Fintype.card α := by
  let β := Quotient (Setoid.ker (record J B))
  let P := recordSystem J B
  letI : Finite β := Finite.of_surjective _ P.onto
  letI := Fintype.ofFinite β
  have ne : ¬ B.Subsingleton := fun h => nt (.inl h)
  obtain ⟨x,hx,y,hy,nxy⟩ := Set.not_subsingleton_iff.mp ne
  refine ⟨β,_,P,?_,Fintype.card_lt_of_surjective_not_injective _ P.onto ?_⟩
  · by_contra! h
    apply nt
    right
    apply Set.eq_univ_of_forall
    intro z
    have eq : record J B x = record J B z :=
      Quotient.exact (Fintype.card_le_one_iff.mp h (P.q x) (P.q z))
    have h' := Set.ext_iff.mp eq 1
    change x ∈ (1 : J) • B ↔ z ∈ (1 : J) • B at h'
    simpa using h'.mp (by simpa using hx)
  · intro inj
    exact nxy (inj (Quotient.sound (within_record hb hx hy)))

theorem partition_of_nonprimitive [Fintype α] [Nontrivial J]
    (h : ¬ IsPreprimitive J α) :
    ∃ (β : Type u) (_ : Fintype β) (_ : Blocks J.subtype β),
      1 < Fintype.card β ∧ Fintype.card β < Fintype.card α := by
  obtain ⟨g,hg⟩ := exists_ne (1 : J)
  have hm : ∃ x : α, x ∉ fixedPoints J α := by
    by_contra! all
    exact hg (Subtype.ext (Equiv.ext (fun x => mem_fixedPoints.mp (all x) g)))
  obtain ⟨x,hx⟩ := hm
  by_contra none
  apply h
  apply IsPreprimitive.of_isTrivialBlock_of_notMem_fixedPoints hx
  intro B _ hb
  exact by_contra fun nt => none (partition_of_block hb nt)

end QIso.Factors
