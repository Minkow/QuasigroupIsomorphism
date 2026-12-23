import Quasigroup.FanTransport

/-! The two-variable instance of the prefix test. Choose the component
parameter away from a witness before avoiding any additional data. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix Rank
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {Q : Rank Y} {i : X ↪ Y} {C b d j l : ℕ} {B E : Finset X} {x y : X}

def Rank.Ends (R : Rank X) (B : Finset X) (l : ℕ) (w : List X) :=
  ∃ (x y : X) (u : Fin l → X), w = [x,y] ∧ R.Apart B x y ∧ R.Fan B x y u

def FixedBase (Q : Rank Y) (i : X ↪ Y) (C b : ℕ) :=
  ∀ (B : Finset X) (t : X) (l : ℕ), (Q.pull i).r B = B.card → B.card ≤ b → l+2 ≤ C^(b+3) →
    Captures C (B.card+1) 2 Q ((insert t B).image i)
      (liftTest i ((Q.pull i).Ends B l))

theorem Prefix.some_tally {A : Type*} [Fintype A] {p : A → Prop}
    (pos : 0 < tally p) : ∃ a, p a := by
  obtain ⟨a,ha⟩ := card_pos.mp pos
  exact ⟨a,(mem_filter.mp ha).2⟩

theorem Prefix.some_remaining {R : Rank Y} {S : Finset Y} {f : List Y → Prop} {q : List Y}
    (pos : 0 < remaining R S f q j) :
    ∃ L : List Y, L.length = j ∧ R.Adds S L ∧ f (L ++ q) := by
  obtain ⟨t,pass,free⟩ := some_tally pos
  exact ⟨(List.ofFn t).reverse,by simp,free.perm (List.reverse_perm _).symm,pass⟩

namespace Region
variable (G : Region Q i C b d)
include G

theorem affordable (size : B.card ≤ b) (pair : (Q.pull i).Apart B x y)
    {u : Fin l → X} (fan : (Q.pull i).Fan B x y u) : l+2 ≤ C^(b+3) := by
  have := G.lower
  have := G.length
  have := card_insert_le y B
  have := card_insert_le x (insert y B)
  exact (pair.threshold.mp ⟨u,fan⟩).trans (((Q.pull i).line_cap B x y).trans
    ((G.span (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))))

theorem fresh_pairs (tests : FixedBase Q i C b) : (Q.pull i).FreshPairs b d := by
  intro S free cap l thick E _ room
  obtain ⟨x,y,u,pair,fan⟩ := thick
  have can := G.affordable cap pair fan
  have := G.length
  have := card_insert_le y S
  have := card_insert_le x (insert y S)
  obtain ⟨t,_,away⟩ := (Q.pull i).large G.rank_bound
    (show (insert x (insert y S)).card < d by omega)
  have xy : (Q.pull i).Apart (insert t S) x y := by
    simpa using pair.adds (adds_one.mpr away)
      ((Q.pull i).spans_of_subset ((subset_insert _ _).trans (subset_insert _ _)))
      ((Q.pull i).member (mem_insert_self _ _)) ((Q.pull i).member
        (mem_insert_of_mem (mem_insert_self _ _)))
  have lo := G.many (E := E) (q := []) (L := [x,y]) (tests S t l free cap can) (by omega) room
    rfl rfl ⟨x,y,u,rfl,pair,fan⟩ (by simpa using adds_pair.mpr xy)
  obtain ⟨T,_,fresh,ok⟩ := some_remaining (Nat.pos_of_mul_pos_left
    ((pow_pos G.pos _).trans_le lo))
  obtain ⟨a,b,v,eq,_,fan'⟩ := ok
  rw [List.append_nil] at eq
  rw [eq] at fresh
  exact ⟨a,b,v,adds_pair.mp fresh,fan'⟩

end Region
end QIso.Geometry
