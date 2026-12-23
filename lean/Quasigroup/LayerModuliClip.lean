import Quasigroup.PrimeCap
import Mathlib.Data.Nat.GCD.BigOperators

/-! Intersect the uniform period bound with the order of the actual section. This uses a gcd on each small prime power and requires no factorization of the section order. -/
set_option autoImplicit false
namespace QIso.LayerModuli
open Separation
universe u v
variable {P : Finset ℕ} {d : ℕ} (cap : Cap P d) (q : ℕ)
set_option maxHeartbeats 690000

def clip (d q p : ℕ) := q.gcd (limit d p)
def active (P : Finset ℕ) (d q : ℕ) := P.filter fun p => clip d q p ≠ 1
def parts (P : Finset ℕ) (d q : ℕ) (i : active P d q) := clip d q i.val
def period (P : Finset ℕ) (d q : ℕ) := ∏ i, parts P d q i

theorem gcd_prod {I : Type*} [DecidableEq I] (f : I → ℕ)
    (h : Pairwise fun i j => (f i).Coprime (f j)) (T : Finset I) :
    q.gcd (∏ i ∈ T, f i) = ∏ i ∈ T, q.gcd (f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T n ih =>
    have c : (f i).Coprime (∏ j ∈ T, f j) :=
      Nat.Coprime.prod_right (fun j m => h (by rintro rfl; contradiction))
    rw [Finset.prod_insert n,Finset.prod_insert n,c.gcd_mul,ih]

include cap in
theorem period_eq : period P d q = q.gcd (common P d) := by
  rw [common,gcd_prod q _ cap.coprime]
  change (∏ i : active P d q, clip d q i.val) = ∏ i : P, clip d q i.val
  rw [←Finset.prod_subtype (active P d q) (fun _ => Iff.rfl) (clip d q),
    ←Finset.prod_subtype P (fun _ => Iff.rfl) (clip d q)]
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro p hp hn
  exact not_not.mp (fun ne => hn (Finset.mem_filter.mpr ⟨hp,ne⟩))

theorem subset : active P d q ⊆ P := Finset.filter_subset _ _

theorem mem (i : active P d q) : i.val ∈ P := subset q i.property

end QIso.LayerModuli

