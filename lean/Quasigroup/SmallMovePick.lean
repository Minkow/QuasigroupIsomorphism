import Quasigroup.SmallMovePool
import Quasigroup.SmallMoveMinimum
import Mathlib.Data.List.MinMax

/-! Compute the order of each candidate once, discard those below the threshold and retain the smallest eligible normal closure. Ties produce exactly the same subgroup. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def ranked (score : List G → ℕ) (r : ℕ) (L : List (List G)) :=
  (L.map fun T => (score T,T)).filter fun t => decide (r < t.1)

def pick (score : List G → ℕ) (r : ℕ) (L : List (List G)) : List G :=
  (((ranked score r L).argmin Prod.fst).getD (0,[])).2

omit [Group G] in
theorem pick_cost {score : List G → ℕ} {L : List (List G)} (a : T ∈ L) (h : r < score T) :
    pick score r L ∈ L ∧ r < score (pick score r L) ∧ score (pick score r L) ≤ score T := by
  have m : (score T,T) ∈ ranked score r L :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,a,rfl⟩,decide_eq_true h⟩
  unfold pick
  cases e : (ranked score r L).argmin Prod.fst with
  | none => simp [List.argmin_eq_none.mp e] at m
  | some z =>
    have p : z ∈ (ranked score r L).argmin Prod.fst := e
    have l := List.le_of_mem_argmin m p
    obtain ⟨u,s⟩ := List.mem_filter.mp (List.argmin_mem p)
    obtain ⟨U,w,rfl⟩ := List.mem_map.mp u
    exact ⟨w,of_decide_eq_true s,l⟩

open Moving
variable [Finite G] {N : Subgroup G} [N.Normal] (gen : groupOf S = ⊤)
    (room : Nat.card G < 2^(k+1)) {score : List G → ℕ}
    (exactOrder : ∀ L, score L = Nat.card (groupOf L))
    (cap : Nat.card (center N)*N.index ≤ r) (high : r < Nat.card N) (q : Quasi N)
    (hit : ∃ x : N, x.val ∈ W ∧ x ∉ center N)

include ok gen room exactOrder cap high q hit
theorem pick_exact :
    let L := candidates member S W k
    pick score r L ∈ L ∧ groupOf (pick score r L) = N := by
  obtain ⟨x,hx,nc⟩ := hit
  let U := NormalList.compute member S [x.val] k
  have e : groupOf U = N := (computed ok gen room x.val).1.trans (span q nc)
  have h : U ∈ candidates member S W k := List.mem_map.mpr ⟨x.val,hx,rfl⟩
  obtain ⟨m,g,l⟩ := pick_cost h (show r < score U by rwa [exactOrder,e])
  rw [exactOrder] at g
  rw [exactOrder,exactOrder,e] at l
  exact ⟨m,identified q (candidates_normal ok gen room m) cap g l⟩

end QIso.SmallMove

