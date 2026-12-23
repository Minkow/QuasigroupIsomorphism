import Quasigroup.CubicLaws
import Quasigroup.CubicKernel

/-! Three special linear groups act through any common image.
Only permutations within each row are used. -/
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

local notation "Grid" => Fin 3 → SL K I
variable (φ : (Fin 3 → SL K I) →* End M)

def row (i : Fin 3) : SL K I →* End M :=
  φ.comp (MonoidHom.mulSingle (fun _ : Fin 3 => SL K I) i)

def planeLetter (K : Type v) [Field K] (p : ℕ) (i : Fin 3) (a : I) : Fin 3 → SL K I :=
  Pi.mulSingle i (single a (turn K p))

theorem separate_rows {i j : Fin 3} (e : i ≠ j) (g h : SL K I) :
    Commute (row φ i g) (row φ j h) :=
  (Pi.mulSingle_commute (f := fun _ => SL K I) e g h).map φ

def grid (p : ℕ) (u : Fin 3 × I) := row φ u.1 (single u.2 (turn K p))

theorem grid_commute (p : ℕ) (i j : Fin 3 × I) : Commute (grid φ p i) (grid φ p j) := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  by_cases e : i = j
  · subst j
    exact (together _ x y).map (row φ i)
  exact separate_rows φ e _ _

theorem grid_law (p : ℕ) : PlaneOrder (grid φ p) p := by
  by_cases h : p = 2
  · right
    refine ⟨by omega,fun i => ?_⟩
    rw [grid,turn,if_pos h,←map_mul,←map_mul,←map_mul,←map_mul,thrice,map_one,map_one]
  left
  refine ⟨Ne.symm h,fun i => ?_⟩
  rw [grid,turn,if_neg h,←map_mul,←map_mul,twice,map_one,map_one]

theorem label_shift (p : ℕ) (σ : Fin 3 → Equiv.Perm I) (i : Fin 3) (a : I) :
    planeLetter K p i a * (fun j => exchange K (σ j)) =
      (fun j => exchange K (σ j)) * planeLetter K p i (σ i a) := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [Pi.mul_apply,planeLetter,Pi.mulSingle_eq_same]
    exact swap _ _ _
  simp only [Pi.mul_apply,planeLetter,Pi.mulSingle_eq_of_ne e,one_mul,mul_one]

theorem grid_rows (p : ℕ) : Rows (grid φ p) := by
  intro σ
  let g : Grid := fun i => exchange K (σ i)
  refine ⟨φ g,System.acts_injectively φ g,?_⟩
  rintro ⟨i,a⟩
  change φ (planeLetter K p i a) * φ g = φ g * φ (planeLetter K p i (σ i a))
  rw [←map_mul,←map_mul,label_shift]

theorem grid_zero [Finite M] (prime : p.Prime) (order : Nat.card M = p^d)
    (small : Nat.card M ^ 2 < p^(Fintype.card I ^ 3)) (a b : I) :
    tri (compareRows (grid φ p) a b) = 0 :=
  mixed_three prime order small (grid_commute φ p) (grid_rows φ p) (grid_law φ p) a b

end PlanarSL
end QIso.Planes
