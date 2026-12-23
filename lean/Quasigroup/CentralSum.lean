import Quasigroup.CentralPiece
import Mathlib.Algebra.BigOperators.Pi

/-! Realize a segment as the product of its actual quotient groups.
The indexing set is finite, so the two universal properties agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

abbrev SumSpace (H : Subgroup G) [H.Normal] (s n : ℕ) := ∀ a : Index s n, Slot H a

def inject (H : Subgroup G) [H.Normal] (s n j : ℕ) (x : G) : SumSpace H s n :=
  if p : Within s n j then
    if q : x ∈ level H j then Pi.single (index p) (put H _ ⟨x,q⟩)
    else 0
  else 0

theorem placed (p : Within s n j) (q : x ∈ level H j) :
    inject H s n j x = Pi.single (index p) (put H (index p) ⟨x,q⟩) := by
  rw [inject,dif_pos p,dif_pos q]

theorem puts (a : Index s n) (x : level H a.val) :
    inject H s n a.val x.val = Pi.single a (put H a x) :=
  placed (valid a) x.property

theorem reads (H : Subgroup G) [H.Normal] (s n j : ℕ) : Read H j (inject H s n j) where
  mul {x y} p q := by
    by_cases h : Within s n j
    · rw [placed h (Subgroup.mul_mem _ p q),placed h p,placed h q]
      have e := put_mul (H := H) (a := index h) ⟨x,p⟩ ⟨y,q⟩
      exact (congrArg (Pi.single (index h)) e).trans (Pi.single_add ..)
    simp [inject,h]
  kill {x} p := by
    by_cases h : Within s n j
    · rw [placed h (decrease H (Nat.le_succ _) p), (zero_iff _).mpr p,Pi.single_zero]
    simp [inject,h]

theorem detects (p : Within s n j) (q : x ∈ level H j) (z : inject H s n j x = 0) :
    x ∈ level H (j+1) := by
  rw [placed p q] at z
  exact (zero_iff (H := H) (a := index p) ⟨x,q⟩).mp
    (Pi.single_injective (index p) (z.trans (Pi.single_zero _).symm))

variable {M : Type v} [AddCommGroup M]
  (f : ℕ → G → M) (r : ∀ i, Within s n i → Read H i (f i))

def join : SumSpace H s n →+ M :=
  AddMonoidHom.mk' (fun x => ∑ a : Index s n, (r _ (valid a)).induced (a := a) (x a))
    (fun x y => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

theorem get (a : Index s n) (x : level H a.val) :
    join f r (inject H s n a.val x.val) = f a.val x.val := by
  rw [puts]
  change (∑ i : Index s n, (r _ (valid i)).induced (a := i)
    (Pi.single (M := Slot H) a (put H a x) i)) = _
  rw [Finset.sum_eq_single a,Pi.single_eq_same]
  · exact (r _ (valid a)).evaluation x
  · intro i _ k
    rw [Pi.single_eq_of_ne k,map_zero]
  simp

def concrete (H : Subgroup G) [H.Normal] (s n : ℕ) : Segment H s n (SumSpace H s n) where
  φ := inject H s n
  read := reads H s n
  outside j p x := by rw [inject,dif_neg p]
  detects _ p _ q := detects p q
  make f r := ⟨join f r,fun _ p x m => get f r (index p) ⟨x,m⟩⟩
  ext {a b} e := by
    have test (i : Index s n) (z : Slot H i) :
        a (Pi.single i z) = b (Pi.single i z) := by
      obtain ⟨x,rfl⟩ := onto H i z
      rw [←puts]
      exact e _ (valid i) _ x.property
    apply AddMonoidHom.ext
    intro t
    rw [←Finset.univ_sum_single t,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => test i _

end QIso.Weighted
