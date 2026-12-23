import Quasigroup.DistanceSplit

/-! For a squarefree common exponent n, every realized tuple of r phases of degree at most a occupies at least n^(-ar) of the group. No arity loss occurs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {I : Type i} {Y : Type w} [Fintype X] [Fintype I]

theorem squarefree (sq : Squarefree n) (w : ∀ x : X, n • x = 0)
    (q : I → X → ZMod n) (x : X) (v : ∀ i, Degree a (q i)) :
    Fintype.card X ≤ n^(a*Fintype.card I)*(fibre q x).card := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases t : n = 1
    · subst n
      have e : fibre q x = univ := by
        ext z
        rw [mem_fibre]
        exact iff_of_true (fun _ => Subsingleton.elim _ _) (mem_univ _)
      rw [e,card_univ,one_pow,one_mul]
    obtain ⟨p,u,m,rfl⟩ := Nat.exists_prime_and_dvd t
    have h := Nat.coprime_of_squarefree_mul sq
    have e : m < p*m := lt_mul_of_one_lt_left
      (Nat.pos_of_ne_zero sq.of_mul_right.ne_zero) u.one_lt
    letI : Fact p.Prime := ⟨u⟩
    letI : Module (ZMod p) (part p X) := AddCommGroup.zmodModule part_exp
    have b := prime (restrict q x (left h)) 0 (restrict_degree x v _)
    have c := ih m e sq.of_mul_right part_exp (restrict q x (right h)) 0
      (restrict_degree x v _)
    refine (bound h w).trans ((Nat.mul_le_mul b c).trans ?_)
    rw [mul_mul_mul_comm,mul_pow]
    exact Nat.mul_le_mul_left _ (joint h q x v)

end QIso.Distance

