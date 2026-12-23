import Quasigroup.AxisProductCut

/-! The exact joint index is the product of the projected indices for an independent family. Off-prime rows can be retained in full. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

def product (E : ∀ i, Subgroup (Covering π a i)) := Subgroup.pi Set.univ E

omit [Finite G] [Fintype ι] in
theorem projected (E : ∀ i, Subgroup (Covering π a i)) :
    (product E).map (natural π a) = Subgroup.pi Set.univ (fun i => (E i).map (roof π a i)) := by
  ext x
  constructor
  · rintro ⟨w,m,rfl⟩ i _
    exact ⟨w i,m i trivial,rfl⟩
  intro m
  choose w k e using fun i => show ∃ v ∈ E i, roof π a i v = x i from m i trivial
  exact ⟨w,fun i _ => k i,funext e⟩

def unpack (D : ∀ i, Subgroup (C i)) :
    Subgroup.pi Set.univ D ≃ (∀ i, D i) where
  toFun x i := ⟨x.val i,x.property i trivial⟩
  invFun x := ⟨fun i => (x i).val,fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem price [∀ i, Finite (C i)] (D : ∀ i, Subgroup (C i)) :
    (Subgroup.pi Set.univ D).index = ∏ i, (D i).index := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Subgroup.pi Set.univ D))
  rw [index_mul_card,Nat.card_congr (unpack D),Nat.card_pi,Nat.card_pi,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => (index_mul_card _).symm

include d in
theorem independent (E : ∀ i, Subgroup (Covering π a i)) :
    (source (product E)).index = ∏ i, ((E i).map (roof π a i)).index := by
  letI : ∀ i, Finite (C i) := fun i => Finite.of_surjective _ (d.onto_roof i)
  rw [index d,projected,price]

include d in
theorem independent_cap (E : ∀ i, Subgroup (Covering π a i)) (k : ι → ℕ)
    (cap : ∀ i, ((E i).map (roof π a i)).index ≤ 2^(k i)) :
    (source (product E)).index ≤ 2^(∑ i, k i) := by
  rw [independent d,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => cap i)

end QIso.AxisProduct

