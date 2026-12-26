import Supplement.LinearModel.Read
import Supplement.Toric.Labels

/-!
# Reading one split coordinate

The single-coordinate reader keeps the original and the shifted
label. A collision would also give a collision on every edge out of
that coordinate. Both labels disappear under every double difference.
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
open Toric

def singleTerm (R : SpecialLinearGroup N K →* Ops V) (ir : i ≠ r) (g a : Kˣ) :
    Ops V × Ops V := (R (diag h ir a), R (diag h ir (g*a)))

def singleRead (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) :=
  let P := cut R (turn h K ij)
  P.prodMap P

theorem single_off (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (ki : k ≠ i) (kj : k ≠ j) (g a : Kˣ) :
    singleRead h R ij (singleTerm h R kr g a) = 0 :=
  Prod.ext (cut_fixed R (skip_diag h ij kr ki.symm ir kj.symm jr a))
    (cut_fixed R (skip_diag h ij kr ki.symm ir kj.symm jr (g*a)))

theorem read_single (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r)
    {u : N} (ur : u ≠ r) (uj : u ≠ j) (ul : u ≠ l) (g a : Kˣ) :
    read h R ij kl (singleTerm h R ur g a) = 0 := by
  have e (b : Kˣ) : pairCut R (turn h K ij) (turn h K kl) (R (diag h ur b)) = 0 := by
    apply cut_zero R (interchanges h K ij kl ik il jk jl)
    by_cases iu : i = u
    · exact Or.inr (skip_diag h kl ur (iu ▸ ik.symm) kr ul.symm lr b)
    exact Or.inl (skip_diag h ij ur iu ir uj.symm jr b)
  exact Prod.ext (e a) (e (g*a))

variable (p : ℕ) [Fact p.Prime] [CharP (Ops V) p] [CharP K p]
include p

theorem single_inj (room : 7 ≤ Fintype.card N) (m : MovingPairs R)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r)
    {g : Kˣ} (gen : ∀ a, a ∈ Submonoid.powers g) (ng : g ≠ 1) :
    Function.Injective (fun a => singleRead h R ij (singleTerm h R ir g a)) := by
  intro a b e
  apply read_inj h p room m ij kl ik il jk jl ir jr kr lr gen ng
  change (cut R (turn h K ij) (R (diag h ir a)), cut R (turn h K ij) (R (diag h ir (g*a)))) =
    (cut R (turn h K ij) (R (diag h ir b)), cut R (turn h K ij) (R (diag h ir (g*b)))) at e
  simp only [cut_apply,swap_diag h ij ir jr,Prod.mk.injEq] at e
  simp only [read_term h R ij kl ik il jk jl ir jr kr lr,e.1,e.2]

end QIso.Supplement.LinearModel
