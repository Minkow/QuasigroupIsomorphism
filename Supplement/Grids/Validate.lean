import Supplement.Grids.Line
import Mathlib.Tactic.Ring

/-!
# Exact charge of two array validations

The shape check finishes before inspecting any entry. Each direction
uses a fresh marker vector per line. On failure all later tests are
skipped, including the entire second grid if the first one fails.
-/
set_option autoImplicit false
namespace QIso.Supplement.Grids
open Input Test
variable {n : ℕ} (D E : Grid)

def shape (n : ℕ) (D : Grid) : Test :=
  (atom (decide (D.size = n))).next fun _ =>
    every fun i : Fin n => atom (decide ((row D i).size = n))

def validate (n : ℕ) (D : Grid) : Test :=
  (shape n D).next fun _ =>
    (every fun i : Fin n => line (entry D i)).next fun _ =>
      every fun j : Fin n => line (fun i => entry D i j)

def pair (n : ℕ) (D E : Grid) : Test :=
  (validate n D).next fun _ => validate n E

def cost (n : ℕ) := 1+n+8*n^2

theorem shape_spec :
    Judges (shape n D) (D.size = n ∧ ∀ i : Fin n, (row D i).size = n) (1+n) := by
  have t := Judges.every fun i : Fin n => Judges.atom_test ((row D i).size = n)
  rw [Nat.mul_one] at t
  exact (Judges.atom_test _).next (b := fun _ => every fun i : Fin n =>
    atom (decide ((row D i).size = n))) t

theorem validate_spec : Judges (validate n D) (Valid n D) (cost n) := by
  have r := Judges.every fun i : Fin n => line_spec (entry D i)
  have c := Judges.every fun j : Fin n => line_spec (fun i => entry D i j)
  rw [cost,show 1+n+8*n^2 = 1+n+(n*(4*n)+n*(4*n)) by ring]
  unfold validate
  apply Judges.congr (Judges.next (shape_spec D) (Judges.next r c))
  constructor
  · rintro ⟨⟨u,v⟩,x,y⟩
    exact ⟨u,v,fun i => (x i).1,fun i _ _ e => (x i).2 e,fun i _ _ e => (y i).2 e⟩
  rintro ⟨u,v,a,b,d⟩
  exact ⟨⟨u,v⟩,fun i => ⟨a i,fun x y => b i x y⟩,
    fun i => ⟨fun j => a j i,fun x y => d i x y⟩⟩

theorem pair_spec : Judges (pair n D E) (Valid n D ∧ Valid n E) (2*cost n) := by
  rw [two_mul]
  exact (validate_spec D).next (b := fun _ => validate n E) (validate_spec E)

theorem stop_first (h : ¬ Valid n D) : pair n D E = validate n D := by
  exact if_neg (mt (validate_spec D).correct.mp h)

end QIso.Supplement.Grids
