import Quasigroup.JointReading

/-! A third realization bridges unrelated choices. The budget accounts
for all original data and three entire lists of new contractions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}

def volume (h r n : ℕ) := (n+1)*slots h r
def oldSize (h r n : ℕ) := (n+1)*(r + slots h r)
def inputSize (h r n : ℕ) := oldSize h r n + 2*volume h r n

structure Supply (R : Rank X) (h r n : ℕ) : Prop where
  support : 1 ≤ r
  budget : ∃ K M, R.Rich h K M ∧ slots h r + reserve h r ≤ K ∧
    inputSize h r n + volume h r n + reserve h r ≤ M

namespace Supply
variable (H : R.Supply h r n) {I J : Finset (R.Code h r)} {V W : List X}
    {f g : R.Code h r → X} {E : Finset X}

omit [Fintype X] in
theorem initial_size (small : I.card ≤ n+1) : (data I).card ≤ oldSize h r n :=
  (size_data I).trans (Nat.mul_le_mul_right _ small)

omit [Fintype X] in
theorem combined (small : I.card ≤ n+1)
    (v : V.length ≤ volume h r n) (w : W.length ≤ volume h r n) :
    (V.toFinset ∪ (W.toFinset ∪ data I)).card ≤ inputSize h r n := by
  have := initial_size small
  have := card_union_le V.toFinset (W.toFinset ∪ data I)
  have := card_union_le W.toFinset (data I)
  have := V.toFinset_card_le
  have := W.toFinset_card_le
  unfold inputSize
  omega

include H

theorem choose (small : I.card ≤ n+1) (inc : data I ⊆ E)
    (cap : E.card ≤ inputSize h r n) :
    ∃ (V : List X) (f : R.Code h r → X), V.length ≤ volume h r n ∧
      R.Adds E V ∧ Realizes I V f := by
  obtain ⟨K,M,rich,fit,space⟩ := H.budget
  have cost : I.card * slots h r ≤ volume h r n := Nat.mul_le_mul_right _ small
  obtain ⟨V,f,nv,fresh,ok⟩ := rich.realize inc fit
    ((Nat.add_le_add_right (Nat.add_le_add cap cost) _).trans space)
  exact ⟨V,f,nv.trans cost,fresh,ok⟩

theorem exists_reading (small : I.card ≤ n+1) :
    ∃ (V : List X) (f : R.Code h r → X), V.length ≤ volume h r n ∧ Realizes I V f := by
  obtain ⟨V,f,len,_,read⟩ := H.choose small (Subset.refl _) ((initial_size small).trans
    (Nat.le_add_right _ _))
  exact ⟨V,f,len,read⟩

theorem agree (small : I.card ≤ n+1)
    (v : V.length ≤ volume h r n) (w : W.length ≤ volume h r n)
    (F : Realizes I V f) (G : Realizes I W g) :
    (R.cut V.toFinset).r (I.image f) = (R.cut W.toFinset).r (I.image g) := by
  obtain ⟨T,t,_,fresh,D⟩ := H.choose small (subset_union_right.trans subset_union_right)
    (combined small v w)
  have l : R.Adds (V.toFinset ∪ data I) T :=
    fresh.weaken (union_subset_union (Subset.refl _) subset_union_right)
  have r' : R.Adds (W.toFinset ∪ data I) T := fresh.weaken subset_union_right
  exact (F.agree D (F.fresh.merge l).swap).trans (G.agree D (G.fresh.merge r').swap).symm

end Supply
end QIso.Geometry.Rank
