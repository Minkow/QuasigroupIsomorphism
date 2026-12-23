import Quasigroup.MedianGraph

/-! The two projection defects of any relation subgroup are controlled by its distance to one graph. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
open Cluster
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (U : AddSubgroup (X × Y))

def vertical := U.comap (AddMonoidHom.inr X Y)
def domain := U.map (AddMonoidHom.fst X Y)

theorem mem_vertical (y : Y) : y ∈ vertical U ↔ (0,y) ∈ U := Iff.rfl

theorem mem_domain (x : X) : x ∈ domain U ↔ ∃ y, (x,y) ∈ U := by
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨y,h⟩
  rintro ⟨y,h⟩
  exact ⟨(x,y),h,rfl⟩

theorem functional (h : vertical U = ⊥) {x : X} {y z : Y}
    (a : (x,y) ∈ U) (b : (x,z) ∈ U) : y = z := by
  have e : y-z ∈ vertical U := (mem_vertical U _).mpr (by
    simpa only [Prod.mk_sub_mk,sub_self] using U.sub_mem a b)
  rw [h,AddSubgroup.mem_bot] at e
  exact sub_eq_zero.mp e

variable [Fintype X] [Fintype Y] (f : X →+ Y)

theorem vertical_bound : Nat.card (vertical U) ≤ ratio U f.graph := by
  let H := U ⊓ f.graph
  let j : vertical U × H → U := fun z =>
    ⟨z.2.val + (0,z.1.val),U.add_mem z.2.property.1 ((mem_vertical U _).mp z.1.property)⟩
  have i : Function.Injective j := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have h : x.val + (0,a.val) = y.val + (0,b.val) := congrArg Subtype.val e
    have u : x.val.1 = y.val.1 := by simpa using congrArg Prod.fst h
    have k : x = y := Subtype.ext ((point x.property.2).symm.trans
      (by rw [u]; exact point y.property.2))
    subst y
    exact Prod.ext (Subtype.ext (congrArg Prod.snd (add_left_cancel h))) rfl
  have h := Nat.card_le_card_of_injective j i
  rw [Nat.card_prod] at h
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (reduce U f.graph).symm) Nat.card_pos

omit [Fintype Y] in
theorem domain_bound : (domain U).index ≤ ratio f.graph U := by
  let j : ↥(f.graph ⊓ U) → domain U := fun z =>
    ⟨z.val.1,(mem_domain U _).mpr ⟨z.val.2,z.property.2⟩⟩
  have i : Function.Injective j := fun x y e => Subtype.ext ((point x.property.1).symm.trans
    (by rw [show x.val.1 = y.val.1 from congrArg Subtype.val e]; exact point y.property.1))
  have h := Nat.card_le_card_of_injective j i
  apply Nat.le_of_mul_le_mul_right (c := Nat.card (domain U)) _ Nat.card_pos
  rw [AddSubgroup.index_mul_card,← graph_size f,← reduce f.graph U]
  exact Nat.mul_le_mul_left _ h

end QIso.Median

