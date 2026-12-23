import Quasigroup.CubicNormal
import Quasigroup.PlaneLinear

/-! The ratio of two equal plane tests normally generates its
row group. One more plane suffices, in both characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

namespace PlanarSL
open Matrix Cross
variable [Field K] [Fintype I] [DecidableEq I] {c : I}

def pairBlock (a b : I) : Set (Fin 2 × I) := {x | x.2 = a ∨ x.2 = b}

theorem single_inside (r : Small K) {i : I} (e : i = a ∨ i = b) :
    Inside (pairBlock a b) (single i r) := by
  rintro ⟨l,j⟩ ⟨k,t⟩ ne
  rw [off,sub_apply,entries] at ne
  by_cases u : j = t
  · subst t
    by_cases v : j = i
    · subst j
      exact ⟨e,e⟩
    simp [v,Matrix.one_apply] at ne
  simp [u] at ne

theorem separate_single (r : Small K) (ne : r ≠ 1) (e : a ≠ b) : single a r ≠ single b r := by
  intro f
  apply ne
  apply SpecialLinearGroup.ext
  intro l k
  have t := congrArg (fun x : SL K I => x.val (l,a) (k,a)) f
  simpa only [entries,if_pos rfl,if_neg e,SpecialLinearGroup.coe_one] using t

variable [Fact p.Prime] [CharP K p]

theorem turn_ne : turn K p ≠ 1 := by
  intro eq
  by_cases h : p = 2
  · have t := congrArg (fun x : Small K => x.val 1 0) eq
    simp [turn,h,cycle] at t
  have t := congrArg (fun x : Small K => x.val 0 0) eq
  have u : (-1:K) = 1 := by simpa [turn,h,minus] using t
  have v : (2:K) = 0 := by rw [←one_add_one_eq_two,←neg_eq_iff_add_eq_zero]; exact u
  have dvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using v)
  exact ((Nat.dvd_prime Nat.prime_two).mp dvd).elim (Fact.out : p.Prime).ne_one h

theorem ratio_normal (e : a ≠ b) (x : c ≠ a) (y : c ≠ b)
    {H : Subgroup (SL K I)} [H.Normal]
    (h : (single b (turn K p))⁻¹ * single a (turn K p) ∈ H) : H = ⊤ := by
  let r := turn K p
  have m : (0,c) ∉ pairBlock a b := fun t => Or.elim t x y
  have d := (single_inside r (Or.inr rfl : b = a ∨ b = b)).inv.mul
    (single_inside r (Or.inl rfl : a = a ∨ a = b))
  exact d.normal (fun n => separate_single r turn_ne e.symm (inv_mul_eq_one.mp n)) m h

end PlanarSL
end QIso.Planes
