import Quasigroup.MoveInduction

/-! Codes for points. We keep the original loops as zero-rank labels
for a total map from the original ground set. A code with a nonempty
auxiliary list must name a nonloop. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {h r K M : ℕ}

def slots (h r : ℕ) := (2*h+1)*r
def reserve (h r : ℕ) := (2*h+3)*(r+1)

structure Code (R : Rank X) (h r : ℕ) where
  P : Finset X
  U : List X
  pt : X
  size : P.card ≤ r
  cost : U.length ≤ (2*h+1)*(R.r P-1)
  fresh : R.Adds P U
  support : R.Has (P ∪ U.toFinset) pt
  nonzero : ¬ R.Has U.toFinset pt ∨ U = []

namespace Code
variable (c : R.Code h r)

theorem length : c.U.length ≤ slots h r := c.cost.trans
  (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ((R.cap _).trans c.size)))

theorem full : (c.P ∪ c.U.toFinset).card ≤ r + slots h r :=
  (card_union_le _ _).trans (Nat.add_le_add c.size (c.U.toFinset_card_le.trans c.length))

def base (I : Finset (R.Code h r)) : Finset X := I.biUnion Code.P
def data (I : Finset (R.Code h r)) := I.biUnion fun c => c.P ∪ c.U.toFinset

variable {c} {I J : Finset (R.Code h r)}
theorem uses (e : c ∈ I) : c.P ⊆ base I := fun _ hx => mem_biUnion.mpr ⟨c,e,hx⟩

theorem requires (e : c ∈ I) : c.P ∪ c.U.toFinset ⊆ data I :=
  fun _ hx => mem_biUnion.mpr ⟨c,e,hx⟩

theorem subdata (inc : I ⊆ J) : data I ⊆ data J := by
  intro x hx
  obtain ⟨c,ci,hx⟩ := mem_biUnion.mp hx
  exact requires (inc ci) hx

theorem base_data (I : Finset (R.Code h r)) : base I ⊆ data I := by
  intro x hx
  obtain ⟨c,ci,hx⟩ := mem_biUnion.mp hx
  exact requires ci (mem_union_left _ hx)

theorem size_data (I : Finset (R.Code h r)) : (data I).card ≤ I.card * (r + slots h r) :=
  card_biUnion_le_card_mul _ _ _ fun c _ => c.full

def original (R : Rank X) (h : ℕ) (hr : 1 ≤ r) (x : X) : R.Code h r where
  P := {x}
  U := []
  pt := x
  size := by simpa
  cost := Nat.zero_le _
  fresh := adds_nil _ _
  support := R.member (by simp)
  nonzero := Or.inr rfl

theorem original_inj (R : Rank X) (h : ℕ) (hr : 1 ≤ r) :
    Function.Injective (original R h hr) := fun _ _ e => congrArg Code.pt e

end Code

variable [Fintype X]

/-- The stabilized-line estimates used throughout the realization. -/
structure Rich (R : Rank X) (h K M : ℕ) : Prop where
  lines : ∃ l, 0 < l ∧ R.Wide h K M l ∧ R.Narrow K l
  room : M < R.r univ

theorem Rich.move (H : R.Rich h K M)
    {S E P : Finset X} {z : X} {U : List X}
    (se : S ⊆ E) (ue : U.toFinset ⊆ E) (pe : P ⊆ E)
    (fit : S.card + U.length + reserve h r ≤ K) (cap : E.card + reserve h r ≤ M)
    (size : P.card ≤ r) (fresh : R.Adds (P ∪ S) U)
    (on : R.Has (P ∪ (U.toFinset ∪ S)) z) (out : ¬ R.Has (U.toFinset ∪ S) z) :
    R.Move S E P U z ((2*h+1)*((R.cut S).r P-1)) := by
  obtain ⟨l,hl,wide,narrow⟩ := H.lines
  have low : reserve h ((R.cut S).r P) ≤ reserve h r :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (((R.cut S).cap P).trans size))
  exact move_point wide narrow hl H.room se ue pe
    ((Nat.add_le_add_left low _).trans fit) ((Nat.add_le_add_left low _).trans cap) fresh on out

theorem Rich.replace (H : R.Rich h K M) (c : R.Code h r) {E : Finset X}
    (le : c.P ∪ c.U.toFinset ⊆ E)
    (fit : slots h r + reserve h r ≤ K) (cap : E.card + reserve h r ≤ M) :
    ∃ (V : List X) (v : X), V.length ≤ slots h r ∧ R.Adds E V ∧
      R.Has (c.P ∪ V.toFinset) v ∧ R.Link (c.U.toFinset ∪ V.toFinset) c.pt v := by
  rcases c.nonzero with hn|empty
  · have h := H.move (S := ∅) (P := c.P) (U := c.U)
      (empty_subset _) (subset_union_right.trans le) (subset_union_left.trans le)
      (by rw [card_empty,zero_add]; exact (Nat.add_le_add_right c.length _).trans fit)
      cap c.size (by simpa using c.fresh) (by simpa using c.support) (by simpa using hn)
    obtain ⟨V,v,n,g,z,e⟩ := h
    rw [cut_empty] at n
    rw [union_empty] at z e
    exact ⟨V,v,n.trans (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans ((R.cap _).trans c.size))),g,z,e.toLink⟩
  · exact ⟨[],c.pt,Nat.zero_le _,adds_nil _ _,by rw [← empty]; exact c.support,Link.refl _ _ _⟩

end QIso.Geometry.Rank
