import Quasigroup.Anchor

/-! A single short contraction producing a third direction can
be chosen independently of a larger prescribed set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix Rank
universe u v
variable {X : Type u} [DecidableEq X] {R : Rank X} {S E : Finset X} {x y z : X} {h d : ℕ}

namespace Rank

def SeedLines (R : Rank X) (h : ℕ) :=
  ∀ x y, R.Apart ∅ x y → ∃ (L : List X) (z : X),
    L.length ≤ h ∧ R.Adds {x,y} L ∧ R.Interior L.toFinset x y z

def Bridges (R : Rank X) (h d : ℕ) :=
  ∀ S E : Finset X, S ⊆ E → E.card+h ≤ d → ∀ x ∈ E, ∀ y ∈ E, R.Apart S x y →
    ∃ (L : List X) (z : X), L.length = h ∧ R.Adds E L ∧ R.Interior (L.toFinset ∪ S) x y z

theorem one_fan (p : R.Interior S x y z) : R.Fan S x y (fun _ : Fin 1 => z) :=
  ⟨fun _ => p,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩

theorem seed_witness [Fintype X] (raw : R.SeedLines h) (pair : R.Apart ∅ x y)
    (room : h+2 ≤ R.r univ) : ∃ (T : List X) (u : Fin 1 → X),
    T.length = h ∧ R.Adds {x,y} T ∧ R.Fan (T.toFinset ∪ ∅) x y u := by
  obtain ⟨L,z,len,g,p⟩ := raw x y pair
  have fan := one_fan p
  rw [← union_empty L.toFinset] at fan
  obtain ⟨T,a,b,c⟩ := extend_fan (empty_subset _) (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) len g fan
    (by have k := card_le_two (a := x) (b := y); omega)
  exact ⟨T,_,a,b,c⟩

theorem seed_start [Fintype X] (raw : R.SeedLines h) (room : h+2 ≤ R.r univ) :
    ∃ B : Finset X, R.r B = B.card ∧ B.card ≤ h ∧ R.Thick B 1 := by
  obtain ⟨x,_,nx⟩ := R.large room (S := ∅) (by rw [card_empty]; omega)
  obtain ⟨y,_,ny⟩ := R.large room (S := {x}) (by rw [card_singleton]; omega)
  obtain ⟨T,u,len,add,fan⟩ := seed_witness raw (x := x) (y := y) ⟨nx,ny⟩ room
  have rank := add.weaken (empty_subset _)
  rw [Adds,union_empty,empty,add_zero] at rank
  rw [union_empty] at fan
  exact ⟨T.toFinset,le_antisymm (R.cap _) (T.toFinset_card_le.trans_eq rank.symm),
    T.toFinset_card_le.trans_eq len,x,y,u,(fan.inner 0).endpoints,fan⟩

end Rank

variable {Y : Type v} [DecidableEq Y] [Fintype X] [Fintype Y]
    {Q : Rank Y} {i : X ↪ Y} {C b : ℕ}

theorem Region.bridges (G : Region Q i C b d) (test : FixedEnds Q i C b)
    (raw : (Q.pull i).SeedLines h) (width : h ≤ b) : (Q.pull i).Bridges h d := by
  intro T F sub room a ha t ht pair
  have hl := G.lower
  have hh := G.length
  have line : 1+2 ≤ C^(b+3) := (show 1+2 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have p := pair.mono (empty_subset _)
  obtain ⟨U,u,len,g,fan⟩ := seed_witness raw p ((show h+2 ≤ d by omega).trans G.rank_bound)
  have low := G.block_bound (E := F) (B := ∅) (S := ∅) (x := a) (y := t)
    test line (by simp) (by simp) (by simpa using p) (by simpa) (by simpa)
    len (by simpa using g) (u := u) (by simpa using fan)
  rw [cut_empty] at low
  obtain ⟨w,add,v,fv⟩ := some_tally (Nat.pos_of_mul_pos_left ((pow_pos G.pos _).trans_le low))
  have xy := pair.adds add ((Q.pull i).spans_of_subset sub) ((Q.pull i).member ha)
    ((Q.pull i).member ht)
  exact ⟨List.ofFn w,v 0,by simp,add,(fv.inner 0).transport
    (union_subset_union (Subset.refl _) (empty_subset _)) xy⟩

end QIso.Geometry
