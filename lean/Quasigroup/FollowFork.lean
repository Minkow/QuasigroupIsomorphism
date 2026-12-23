import Quasigroup.FollowReplace
import Quasigroup.FollowExtend

/-! An explicit list of children with exact union semantics. A failed size comparison discards all children without needing to decide isomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

omit [Fintype α]

structure Fork (V : View C Q) (D : Config P) (k : ℕ) where
  branches : List (View D Q)
  count : branches.length ≤ k
  sound : ∀ W ∈ branches, W.live ⊆ V.live
  covers : ∀ g ∈ V.live, ∃ W ∈ branches, g ∈ W.live

namespace Fork
variable {V : View C Q}

theorem union_iff (u : Fork V D k) (g : Perm α) :
    g ∈ V.live ↔ ∃ W ∈ u.branches, g ∈ W.live :=
  ⟨u.covers _,by rintro ⟨W,h,q⟩; exact u.sound W h q⟩

def one (W : View D Q) (same : W.live = V.live) : Fork V D 1 where
  branches := [W]
  count := le_rfl
  sound := by
    intro U u
    obtain rfl := List.mem_singleton.mp u
    exact same.subset
  covers g h := ⟨W,List.mem_singleton_self _,same.symm.subset h⟩

def nil (bad : ∀ g, g ∉ V.live) : Fork V D k where
  branches := []
  count := Nat.zero_le _
  sound _ h := (List.not_mem_nil h).elim
  covers g h := (bad g h).elim

def cap (V : View C Q) (k : ℕ) (xs : List (View D Q))
    (safe : ∀ W ∈ xs, W.live ⊆ V.live)
    (hit : ∀ g ∈ V.live, xs.length ≤ k ∧ ∃ W ∈ xs, g ∈ W.live) :
    Fork V D k :=
  if t : xs.length ≤ k then ⟨xs,t,safe,fun g h => (hit g h).2⟩
  else nil fun g h => t (hit g h).1

def indexed {I : Type v} (V : View C Q) (k : ℕ) (A : Finset I) (u : I → View D Q)
    (safe : ∀ i ∈ A, (u i).live ⊆ V.live)
    (hit : ∀ g ∈ V.live, A.card ≤ k ∧ ∃ i ∈ A, g ∈ (u i).live) : Fork V D k :=
  cap V k (A.toList.map u)
    (by
      intro W h
      obtain ⟨i,v,rfl⟩ := List.mem_map.mp h
      exact safe i (mem_toList.mp v))
    (by
      intro g h
      obtain ⟨m,i,r,t⟩ := hit g h
      exact ⟨by simpa only [List.length_map,length_toList] using m,
        u i,List.mem_map_of_mem (mem_toList.mpr r),t⟩)

end Fork

end QIso.Follow

