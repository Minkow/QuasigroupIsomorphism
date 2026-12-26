import Supplement.LinearModel.Mixed

/-!
# Reading a parameter from two sums of operators

Use the same generator in the second coordinate of each summand.
Reading at a pair applies the two signed interchanges, subtracting
each conjugate. This turns each of the sums into one product of
differences. The two resulting products determine the parameter.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}
variable (h : 5 ≤ Fintype.card N) {r : N} [Finite K]

def term (R : SpecialLinearGroup N K →* Ops V) (ir : i ≠ r) (kr : k ≠ r)
    (g a : Kˣ) : Ops V × Ops V :=
  (R (diag h ir a * diag h kr g), R (diag h ir (g*a) * diag h kr g))

def read (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) (kl : k ≠ l) :=
  let P := pairCut R (turn h K ij) (turn h K kl)
  P.prodMap P

theorem read_term (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r) (g a : Kˣ) :
    read h R ij kl (term h R ir kr g a) =
      ((R (diag h ir a)-R (diag h jr a)) * (R (diag h kr g)-R (diag h lr g)),
       (R (diag h ir (g*a))-R (diag h jr (g*a))) * (R (diag h kr g)-R (diag h lr g))) := by
  have t (s : Kˣ) := cut_product R (skip_diag h ij kr ik ir jk jr g)
    (skip_diag h kl ir ik.symm kr il.symm lr s) (interchanges h K ij kl ik il jk jl)
  simp only [swap_diag h ij ir jr,swap_diag h kl kr lr] at t
  exact Prod.ext (t a) (t (g*a))

theorem read_off (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r)
    {u v : N} (ur : u ≠ r) (vr : v ≠ r) (uj : u ≠ j) (vj : v ≠ j) (ul : u ≠ l) (vl : v ≠ l)
    (other : (u ≠ i ∧ v ≠ i) ∨ (u ≠ k ∧ v ≠ k)) (g a : Kˣ) :
    read h R ij kl (term h R ur vr g a) = 0 := by
  have t (s : Kˣ) : pairCut R (turn h K ij) (turn h K kl)
      (R (diag h ur s * diag h vr g)) = 0 := by
    apply cut_zero R (interchanges h K ij kl ik il jk jl)
    rcases other with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ((skip_diag h ij ur x.symm ir uj.symm jr s).mul_right
        (skip_diag h ij vr y.symm ir vj.symm jr g))
    exact Or.inr ((skip_diag h kl ur x.symm kr ul.symm lr s).mul_right
      (skip_diag h kl vr y.symm kr vl.symm lr g))
  exact Prod.ext (t a) (t (g*a))

variable (p : ℕ) [Fact p.Prime] [CharP (Ops V) p] [CharP K p]
include p

theorem read_inj (room : 7 ≤ Fintype.card N) (m : MovingPairs R)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r)
    {g : Kˣ} (gen : ∀ a, a ∈ Submonoid.powers g) (ng : g ≠ 1) :
    Function.Injective (fun a => read h R ij kl (term h R ir kr g a)) := by
  intro a b e
  simp only [read_term h R ij kl ik il jk jl ir jr kr lr,Prod.mk.injEq] at e
  let U := R.comp (diag h ir)
  let W := R.comp (diag h jr)
  let Z := R (diag h kr g)-R (diag h lr g)
  have t (a b : Kˣ) : Commute (U a) (W b) := (commute_diag h ir jr a b).map R
  have s := shifted (Z := Z) (a := a) (b := b) t gen e.1 e.2
  have w := remove_square p (Nat.sub_pos_of_lt Finite.one_lt_card) (coprime K p)
    (t (b⁻¹*a) (b⁻¹*a))
    (by change R (diag h ir (b⁻¹*a)) ^ _ = _; rw [←map_pow,per_diag,map_one])
    (by change R (diag h jr (b⁻¹*a)) ^ _ = _; rw [←map_pow,per_diag,map_one]) s
  by_contra ne
  exact nonzero_pair h room m ij kl ik il ir jr kr lr
    (show b⁻¹*a ≠ 1 from mt inv_mul_eq_one.mp (Ne.symm ne)) ng w

end QIso.Supplement.LinearModel
