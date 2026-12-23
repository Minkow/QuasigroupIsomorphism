import Quasigroup.MedianModular

/-! The largest minimizer exists on the full lattice. A tie is resolved by taking the largest order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
variable {G : Type u} [AddCommGroup G] [Finite G] {I : Type v}
  {F : Finset I} {S : I → AddSubgroup G} {U V : AddSubgroup G}

def Best (F : Finset I) (S : I → AddSubgroup G) (U : AddSubgroup G) :=
  ∀ V, score F S U ≤ score F S V

def Greatest (F : Finset I) (S : I → AddSubgroup G) (U : AddSubgroup G) :=
  Best F S U ∧ ∀ V, Best F S V → V ≤ U

theorem join (u : Best F S U) (v : Best F S V) : Best F S (U ⊔ V) := by
  intro W
  apply Nat.le_of_mul_le_mul_left (c := score F S (U ⊓ V)) _ (score_pos _ _ _)
  exact (score_submod U V F S).trans (Nat.mul_le_mul (u _) (v _))

theorem greatest_of_card (u : Best F S U)
    (h : ∀ V, Best F S V → Nat.card V ≤ Nat.card U) : Greatest F S U := by
  refine ⟨u,fun V v => ?_⟩
  have e : U = U ⊔ V :=
    AddSubgroup.eq_of_le_of_card_ge le_sup_left (h _ (join u v))
  exact le_sup_right.trans e.ge

omit [Finite G] in
theorem unique (u : Greatest F S U) (v : Greatest F S V) : U = V :=
  le_antisymm (v.2 _ u.1) (u.2 _ v.1)

theorem exists_greatest (F : Finset I) (S : I → AddSubgroup G) :
    ∃! U, Greatest F S U := by
  letI : Finite (AddSubgroup G) :=
    Finite.of_injective (fun K : AddSubgroup G => (K : Set G)) SetLike.coe_injective
  letI := Fintype.ofFinite (AddSubgroup G)
  obtain ⟨U,_,u⟩ := exists_min_image univ (score F S) univ_nonempty
  let L := univ.filter (Best F S)
  have n : U ∈ L := mem_filter.mpr ⟨mem_univ _,fun _ => u _ (mem_univ _)⟩
  obtain ⟨V,hv,r⟩ := exists_max_image L (fun Z => Nat.card Z) ⟨U,n⟩
  have g := greatest_of_card (mem_filter.mp hv).2
    (fun _ h => r _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact ⟨V,g,fun _ w => unique w g⟩

def center (F : Finset I) (S : I → AddSubgroup G) :=
  (exists_greatest F S).exists.choose

theorem canonical (F : Finset I) (S : I → AddSubgroup G) :
    Greatest F S (center F S) := (exists_greatest F S).exists.choose_spec

end QIso.Median

