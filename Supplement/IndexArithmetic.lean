import Supplement.CentralLift
import Quasigroup.SocleAut

/-!
# Uniform integer bounds for the small-index reduction

Here a denotes a dimension of a matrix algebra over its central field,
not a natural-module dimension. The product of the algebra dimensions
does not exceed d². No logarithm of a real variable is needed.
-/
set_option autoImplicit false
namespace QIso.Supplement.Index
variable {a b d k q s t : ℕ}

theorem square (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [pow_succ 2]
    have z : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    rcases z with rfl|rfl|z
    · norm_num
    · norm_num
    nlinarith

theorem square_cap (h : 2^k ≤ d^2) : (k+1)^2 ≤ 16*d := by
  have u : (2^(k/2))^2 ≤ d^2 := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h
  have f : 2^(k/2) ≤ d := by nlinarith
  have e : k+1 ≤ 2*(k/2+1) := by omega
  have b := Nat.pow_le_pow_left e 2
  nlinarith [square (k/2)]

theorem log_small (ht : 0 < t) (b : t ≤ a) (hq : 2 ≤ q) :
    t^(Nat.log 2 t + 1) ≤ q^(6*a) := by
  let r := Nat.log 2 t
  have c : t ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have z : 2^r ≤ a := (Nat.pow_log_le_self _ ht.ne').trans b
  refine (Nat.pow_le_pow_left c (r+1)).trans ?_
  rw [←pow_mul,←sq]
  exact (Nat.pow_le_pow_left hq _).trans
    (Nat.pow_le_pow_right (by omega) (by have := square r; omega))

theorem log_large (ht : 0 < t) (b : t ≤ d^2) (hq : 2 ≤ q) :
    t^(Nat.log 2 t + 1) ≤ q^(24*d) := by
  let r := Nat.log 2 t
  have c : t ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le
  have z : 2^r ≤ d^2 := (Nat.pow_log_le_self _ ht.ne').trans b
  refine (Nat.pow_le_pow_left c (r+1)).trans ?_
  rw [←pow_mul,←sq]
  exact (Nat.pow_le_pow_left hq _).trans
    (Nat.pow_le_pow_right (by omega) (by have := square_cap z; omega))

theorem scale_prod (ha : 2 ≤ a) (hk : 1 ≤ k) : k*a ≤ a^k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ,add_mul,one_mul]
    nlinarith [Nat.mul_le_mul_left (a^k) ha]

theorem scale_large (ha : 2 ≤ a) (hk : 2 ≤ k) (prod : a^k ≤ d^2) : k*a ≤ 4*d := by
  have cap : k^2 ≤ 16*a^(k-2) := by
    have h := square k
    have c := Nat.pow_le_pow_left ha (k-2)
    have u : 2^k = 2^(k-2) * 4 := by
      calc
        _ = 2^(k-2+2) := congrArg (2^·) (by omega)
        _ = _ := by rw [pow_add]; norm_num
    nlinarith
  have m := Nat.mul_le_mul_right (a^2) cap
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel hk] at m
  nlinarith

theorem choices (hq : 2 ≤ q) (hs : s ≤ q^a) :
    (k * s^2)^k ≤ q^(k^2 + 2*(k*a)) := by
  have z := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hq k)
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul z (Nat.pow_le_pow_left hs 2)) k).trans ?_
  rw [←pow_mul,←pow_add,←pow_mul]
  exact le_of_eq (congrArg (q^·) (by ring))

theorem many_small (hq : 2 ≤ q) (hs : s ≤ q^a) (ha : 2 ≤ a)
    (hk : 1 ≤ k) (prod : a^k ≤ b) : (k * s^2)^k ≤ q^(6*b) := by
  have u := (Nat.pow_le_pow_left ha k).trans prod
  apply (choices hq hs).trans
  apply Nat.pow_le_pow_right (by omega)
  nlinarith [square k,scale_prod ha hk]

theorem many_large (hq : 2 ≤ q) (hs : s ≤ q^a) (ha : 2 ≤ a)
    (hk : 2 ≤ k) (prod : a^k ≤ d^2) : (k * s^2)^k ≤ q^(24*d) := by
  have u := (Nat.pow_le_pow_left ha k).trans prod
  apply (choices hq hs).trans
  apply Nat.pow_le_pow_right (by omega)
  nlinarith [square_cap u,scale_large ha hk prod]

theorem sum_prod {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x) : l.sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have t : ∀ y ∈ l, 2 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have z := ih t
    rw [List.sum_cons,List.prod_cons]
    rcases l with _|⟨y,l⟩
    · simp
    have hy := t y (List.mem_cons_self ..)
    have b : 2 ≤ (y::l).sum := by rw [List.sum_cons]; omega
    nlinarith

private theorem running {l : List ℕ} (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ d)
    (lo : 1 ≤ b) (hi : b ≤ d) (all : b*l.prod ≤ d^2) :
    l.sum + (if b = 1 then 0 else b) ≤ 3*d := by
  induction l generalizing b with
  | nil => simp; split <;> omega
  | cons x l ih =>
    obtain ⟨hx,xd⟩ := h x (List.mem_cons_self ..)
    have t : ∀ y ∈ l, 2 ≤ y ∧ y ≤ d := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.prod_cons,←mul_assoc] at all
    rw [List.sum_cons]
    by_cases e : b*x ≤ d
    · have a : 2 ≤ b*x := by nlinarith
      have w := ih t (by omega : 1 ≤ b*x) e all
      rw [if_neg (show b*x ≠ 1 by omega)] at w
      split
      · subst b; omega
      have : 2 ≤ b := by omega
      nlinarith
    have p : l.prod ≤ d := by
      by_contra! u
      exact all.not_gt (by nlinarith)
    have s := sum_prod (l := l) (fun y hy => (t y hy).1)
    split <;> omega

theorem total {l : List ℕ} (pos : 0 < d) (h : ∀ x ∈ l, 2 ≤ x ∧ x ≤ d)
    (prod : l.prod ≤ d^2) : l.sum ≤ 3*d := by
  simpa using running h le_rfl pos (by simpa using prod : 1*l.prod ≤ d^2)

end QIso.Supplement.Index
