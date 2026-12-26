import Supplement.LinearModel.Diagonal

/-!
# Detecting a disjoint pair by diagonal differences

Commuting each diagonal with a transvection on a fresh coordinate
gives two disjoint roots. The argument also works when a diagonal
is an involution. In particular it covers the split torus over F₃.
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
variable (h : 5 ≤ Fintype.card N) {r : N}
open LinearPair

theorem quiet (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (a : K) (b : Kˣ) :
    Commute (diag h kl b) (move K ij a) := by
  have t := LinearPair.conjugate h ((std K h).torus_weight kl b) ij a
  simp only [Equiv.refl_apply,scalars,if_neg ik,if_neg il,if_neg jk,if_neg jl,
    Units.val_one,one_mul,div_one] at t
  exact mul_inv_eq_iff_eq_mul.mp t

theorem detect (room : 7 ≤ Fintype.card N) (m : MovingPairs R)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    {a b : Kˣ} (na : a ≠ 1) (nb : b ≠ 1) : ¬ Apart R (diag h ij a) (diag h kl b) := by
  intro e
  obtain ⟨t,ti,tj,tk,tl,_,_⟩ := spare room i j k l i j
  obtain ⟨u,ui,uj,uk,ul,ut,_⟩ := spare room i j k l t t
  have w := e.right (quiet h ti.symm kl ik il tk tl 1 b).symm
  rw [scale_root h ij ti.symm tj.symm] at w
  have v := (w.flip (quiet h ti.symm kl ik il tk tl _ _).symm).right
    (parallel uk.symm ti.symm tk.symm ui 1 _)
  rw [scale_root h kl uk.symm ul.symm] at v
  exact m uk.symm ti.symm ik.symm tk.symm ui ut
    (sub_ne_zero.mpr (fun r => nb (Units.ext r)))
    (sub_ne_zero.mpr (fun r => na (Units.ext r))) v

variable [Finite K]

omit [Finite K] in
theorem evaluate (R : SpecialLinearGroup N K →* Ops V)
    (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r) (a : Kˣ) :
    R (diag h ir a) - R (diag h jr a) = R (diag h jr a) * diff R (diag h ij a) := by
  rw [triangle h ij ir jr,map_mul,diff,mul_sub,mul_one]

theorem nonzero_pair (room : 7 ≤ Fintype.card N) (m : MovingPairs R)
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (lr : l ≠ r)
    {a b : Kˣ} (na : a ≠ 1) (nb : b ≠ 1) :
    (R (diag h ir a)-R (diag h jr a)) * (R (diag h kr b)-R (diag h lr b)) ≠ 0 := by
  intro z
  have d := (Commuting.commute R (commute_diag h lr ij b a)).symm
  rw [evaluate h R ij ir jr,evaluate h R kl kr lr,mul_assoc,d.left_comm,←mul_assoc,
    ←map_mul] at z
  apply detect h room m ij kl ik il na nb
  let s := diag h jr a * diag h lr b
  have t := congrArg (fun x => R s⁻¹ * x) z
  change R s⁻¹ * (R s * _) = R s⁻¹ * 0 at t
  rwa [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul,mul_zero] at t

end QIso.Supplement.LinearModel
