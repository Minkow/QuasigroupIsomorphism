import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Fintype

/-! Use two nonconstant rows instead of counting supports by their
cardinalities. No alternating-group transitivity theorem is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

variable (c : I → K) (a b : I)

def shift (x : I) : Equiv.Perm I :=
  if x = b then Equiv.refl I else Equiv.swap x (if c x = c a then b else a)

variable {c a b}

theorem away (e : c a ≠ c b) {x y : I} (p : x ≠ a) (q : x ≠ b) (r : x ≠ y) :
    c (shift c a b x x) ≠ c (shift c a b y x) := by
  have t : shift c a b y x = x := by
    unfold shift
    split
    · rfl
    exact Equiv.swap_apply_of_ne_of_ne r (by split <;> assumption)
  rw [t,shift,if_neg q,Equiv.swap_apply_left]
  split
  · rename_i h
    rwa [h,ne_comm]
  exact Ne.symm (by assumption)

theorem distinct (e : c a ≠ c b) :
    Function.Injective (fun x => c ∘ shift c a b x) := by
  have ab : a ≠ b := fun h => e (h ▸ rfl)
  have t : c (shift c a b a a) ≠ c (shift c a b b a) := by
    simp [shift,ab,e.symm]
  intro x y eq
  by_contra s
  have ax : x = a ∨ x = b := or_iff_not_imp_left.mpr fun h => by
    by_contra k
    exact away e h k s (congrFun eq x)
  have ay : y = a ∨ y = b := or_iff_not_imp_left.mpr fun h => by
    by_contra k
    exact away e h k (Ne.symm s) (congrFun eq.symm y)
  rcases ax with rfl|rfl <;> rcases ay with u|u <;> subst y
  · exact s rfl
  · exact t (congrFun eq _)
  · exact t (congrFun eq.symm _)
  exact s rfl

abbrev PairIndex (I : Type u) := Bool × I

def each (c : PairIndex I → K) (i j : I) (x : I × I) : Equiv.Perm (PairIndex I) :=
  Equiv.prodCongrRight (fun b => shift (fun t => c (b,t)) i j (if b then x.2 else x.1))

theorem two_rows (c : PairIndex I → K) (i j : I) (p : c (false,i) ≠ c (false,j))
    (q : c (true,i) ≠ c (true,j)) : Function.Injective (fun x => c ∘ each c i j x) := by
  intro x y e
  exact Prod.ext (distinct (c := fun t => c (false,t)) p (funext fun r => congrFun e (false,r)))
    (distinct (c := fun t => c (true,t)) q (funext fun r => congrFun e (true,r)))

theorem orbit (c : PairIndex I → K) {i j : I} (ne : i ≠ j) (p : c (false,i) ≠ c (true,i))
    (q : c (false,j) ≠ c (true,j)) :
    ∃ P : I × I → Equiv.Perm (PairIndex I), Function.Injective (fun x => c ∘ P x) := by
  let s := Equiv.swap (true,i) (false,j)
  let d := c ∘ s
  have t : d (false,i) ≠ d (false,j) := by
    simpa [d,s,Equiv.swap_apply_def,ne] using p
  have u : d (true,i) ≠ d (true,j) := by
    simpa [d,s,Equiv.swap_apply_def,ne.symm] using q
  exact ⟨fun x => (each d i j x).trans s,two_rows d i j t u⟩

end QIso.Planes
