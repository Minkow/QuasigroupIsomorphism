import Quasigroup.ShiftFan

/-! Construct all the line data needed in the completion argument.
The remaining geometric inputs are a short circuit through each
independent pair, and the weights of the closed subtables. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank
universe u v
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X}
    {b d C K M h r n : ℕ}

omit [Fintype X] in
theorem Rank.Anchor.wide (A : R.Anchor b K) (pairs : R.FreshPairs b d)
    (aux : R.Bridges h d) (cost : b+M+(2*h+2) ≤ d) :
    (R.cut A.base).Wide (2*h+2) K M A.l := by
  intro S E sub _ space x xe y ye pair
  let B := A.base
  have size := A.size
  have lim : (E ∪ B).card+(2*h+2) ≤ d := by
    have := card_union_le E A.base
    unfold B
    omega
  obtain ⟨a,t,u,new,fan⟩ := pairs B A.free (by unfold B; omega) _ A.good (E ∪ B)
    subset_union_right (by omega)
  have se := union_subset_union sub (Subset.refl B)
  have first := fan.transport subset_union_right (new.mono se)
  obtain ⟨T,len,add,last⟩ := aux.move_both se (mem_union_left _ xe) (mem_union_left _ ye)
    new (cut_apart.mp pair) first lim
  exact ⟨T,u,len.le,(cut_adds ..).mpr add,cut_fan.mpr (by rw [union_assoc]; exact last)⟩

theorem Rank.Anchor.room (A : R.Anchor b K) (hi : d ≤ R.r univ)
    (cost : b+M < d) : M < (R.cut A.base).r univ := by
  have k := R.cut_rank A.base univ
  rw [union_eq_left.mpr (subset_univ _),A.free] at k
  have := A.size
  omega

namespace Region
variable {Y : Type v} [DecidableEq Y] [Fintype Y] {Q : Rank Y} {i : X ↪ Y}
    (G : Region Q i C b d) (ends : FixedEnds Q i C b) (bases : FixedBase Q i C b)
    (raw : (Q.pull i).SeedLines h) (W : (Q.pull i).LineWeight C d)
    {t : ℕ} (lg : C ≤ 2^t) (stages : h+6*t*K ≤ b)
    (space : b+2*(b+2) ≤ d) (cost : b+M+(2*h+2) ≤ d)
    (support : 1 ≤ r) (window : r+10 ≤ n)
    (steps : 10*slots (2*h+2) r + reserve (2*h+2) r ≤ K)
    (capacity : inputSize (2*h+2) r n + volume (2*h+2) r n + reserve (2*h+2) r ≤ M)
include G ends bases raw W lg stages space cost support window steps capacity

theorem make_scene :
    ∃ B : Finset X, (Q.pull i).r B = B.card ∧ B.card+K ≤ b ∧
      ∃ D : ((Q.pull i).cut B).Scene (2*h+2) r n, D.l+2 < C^3 := by
  have pair := G.fresh_pairs bases
  have third := G.bridges ends raw (by omega)
  obtain ⟨B,free,len,start⟩ := seed_start raw ((show h+2 ≤ d by omega).trans G.rank_bound)
  obtain ⟨A⟩ := stabilize W pair G.lower space free len start lg stages
  exact ⟨A.base,A.free,A.size,
    ⟨K,M,A.l,support,window,A.positive,A.wide pair third cost,A.narrow,
      A.room G.rank_bound (by omega),steps,capacity⟩,A.bound W pair G.lower space⟩

theorem complete (hb : 10 ≤ b) (fit : 4*(2*h+2)+4 ≤ n) (margin : b+2*(2*h+2)+3 ≤ d) :
    ∃ B : Finset X, (Q.pull i).r B = B.card ∧ B.card+K ≤ b ∧
      ∃ D : ((Q.pull i).cut B).Scene (2*h+2) r n, D.l+2 < C^3 ∧
        ∀ P : Finset (((Q.pull i).cut B).Code (2*h+2) r),
          (∀ c ∈ P, D.OnPair c) → Set.InjOn (D.joint.direction ∅) ↑P →
          P.card ≤ Fintype.card Y*C^(3*(2*(2*h+2)+1)*(b+(2*(2*h+2)+1))) := by
  obtain ⟨B,free,size,D,line⟩ := G.make_scene ends bases raw W lg stages space cost
    support window steps capacity
  have a : 2*(2*h+2)+1 ≤ slots (2*h+2) r := Nat.le_mul_of_pos_right _ support
  exact ⟨B,free,size,D,line,fun _ => G.pair_estimate ends D line free (by omega)
    fit hb margin⟩

end Region
end QIso.Geometry
