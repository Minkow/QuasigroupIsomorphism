import Quasigroup.CorrectPrimitive

/-! At most n/2^r of the address space is lost when only primitive directions are read. The proof uses one translate for each annihilator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


def lost (n r : ℕ) [NeZero n] : Finset (Address n r) :=
  univ.filter fun a => ¬Primitive a

def zeroes (c : ZMod n) := univ.filter fun x => c*x = 0

theorem half {c : ZMod n} (v : c ≠ 0) : (zeroes c).card ≤ n/2 := by
  let g := fun x : ZMod n => x+1
  have u : Disjoint (zeroes c) ((zeroes c).image g) := by
    apply disjoint_left.mpr
    intro x a b
    obtain ⟨y,h,rfl⟩ := mem_image.mp b
    have y0 := (mem_filter.mp h).2
    have t := (mem_filter.mp a).2
    change c*(y+1) = 0 at t
    rw [mul_add,y0,mul_one,zero_add] at t
    exact v t
  have j : Function.Injective g := fun _ _ h => add_right_cancel h
  have w := card_le_univ (zeroes c ∪ (zeroes c).image g)
  rw [card_union_of_disjoint u,card_image_of_injective _ j,ZMod.card] at w
  omega

theorem volume : 2^r * (lost n r).card ≤ n * Fintype.card (Address n r) := by
  let S := (univ : Finset (ZMod n)).erase 0
  let V (c : ZMod n) : Finset (Address n r) := Fintype.piFinset fun _ => zeroes c
  have t : lost n r ⊆ S.biUnion V := by
    intro a h
    obtain ⟨c,y,b⟩ := annihilator (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨y,mem_univ _⟩,
      Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,b i⟩⟩
  have b (c) (h : c ∈ S) : (V c).card ≤ (n/2)^r := by
    simp only [V,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (half (mem_erase.mp h).1) _
  have z : S.card ≤ n := (card_le_univ S).trans_eq (ZMod.card n)
  have y := ((card_le_card t).trans (card_biUnion_le_card_mul _ V _ b)).trans
    (Nat.mul_le_mul_right _ z)
  have e : Fintype.card (Address n r) = n^r := by
    unfold Address
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  refine (Nat.mul_le_mul_left _ y).trans ?_
  rw [mul_left_comm,← mul_pow,e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end QIso.Correct

