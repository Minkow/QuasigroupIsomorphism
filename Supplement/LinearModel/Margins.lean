import Supplement.LinearModel.Split

/-!
# Integer margins for linear representations

In small matrix dimension, the given module dimension forces the
field to be large. The split torus then contradicts the order test.
For larger matrices, the available space is too small to record
independent data on all unordered pairs.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {q n d : ℕ}

theorem ceiling {s : ℕ} (hd : 2 ^ s ≤ d) (big : d ^ 19 < q ^ (n ^ 2)) {a : ℕ}
    (le : q ≤ 2 ^ a) : s * 19 < a * n ^ 2 := by
  have t := lt_of_le_of_lt (Nat.pow_le_pow_left hd 19)
    (big.trans_le (Nat.pow_le_pow_left le (n ^ 2)))
  rw [←pow_mul,←pow_mul] at t
  by_contra! h
  exact t.not_ge (Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) h)

theorem large (h : 5 ≤ n) (hd : 2 ^ 36 ≤ d) (big : d ^ 19 < q ^ (n ^ 2))
    (lower : (q-1) ^ (n-2) ≤ d) : 11 ≤ n := by
  by_contra! small
  have hq : 16 ≤ q := by
    by_contra! bad
    have r := ceiling hd big (a := 4) (by omega)
    nlinarith
  have c : q ^ 3 ≤ (q-1) ^ 4 := by
    have t := Nat.pow_le_pow_left (show q ≤ 2*(q-1) by omega) 4
    rw [mul_pow,show 2^4 = 16 by decide,pow_succ' q 3] at t
    exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hq).trans t) (by decide : 0 < 16)
  have margin : n ^ 2 * 4 ≤ 3 * (n-2) * 19 := by
    nlinarith [show 3*(n-2)+6 = 3*n by omega,
      Nat.mul_le_mul_left 4 (show n^2+50 ≤ 15*n by nlinarith)]
  have m := (Nat.pow_le_pow_left c (n-2)).trans (by
    rw [←pow_mul,mul_comm, pow_mul]; exact Nat.pow_le_pow_left lower 4 :
    ((q-1)^4)^(n-2) ≤ d^4)
  have t := Nat.pow_le_pow_left m 19
  rw [←pow_mul,←pow_mul,←pow_mul,mul_comm 4 19,pow_mul d,←mul_assoc 3] at t
  have w := (Nat.pow_le_pow_right (by omega : 0 < q) margin).trans t
  rw [pow_mul] at w
  exact (Nat.pow_lt_pow_left big (by decide : 4 ≠ 0)).not_ge w

theorem margin (h : 11 ≤ n) :
    n ^ 2 * 4 ≤ (n-3).choose 2 * 19 := by
  rw [Nat.choose_two_right]
  have u : (n-3)*(n-3-1)+7*n = n^2+12 := by
    have a : n-3+3 = n := by omega
    have b : n-3-1+4 = n := by omega
    nlinarith [congrArg₂ Nat.mul a b]
  nlinarith [Nat.div_add_mod ((n-3)*(n-3-1)) 2,
    Nat.mod_lt ((n-3)*(n-3-1)) (by decide : 0 < 2)]

theorem no_record (h : 11 ≤ n) (hq : 3 ≤ q) (big : d ^ 19 < q ^ (n ^ 2))
    (lower : (q-1) ^ ((n-3).choose 2) ≤ d ^ 2) : False := by
  have c : q ≤ (q-1)^2 := by nlinarith [show q-1+1 = q by omega]
  have t := (Nat.pow_le_pow_left c _).trans (by
    rw [←pow_mul,mul_comm, pow_mul]; exact Nat.pow_le_pow_left lower 2 :
    ((q-1)^2)^((n-3).choose 2) ≤ (d^2)^2)
  have u := Nat.pow_le_pow_left t 19
  rw [←pow_mul,←pow_mul,←pow_mul,show 2*2*19 = 19*4 by decide,pow_mul d] at u
  have w := (Nat.pow_le_pow_right (by omega : 0 < q) (margin h)).trans u
  rw [pow_mul] at w
  exact (Nat.pow_lt_pow_left big (by decide : 4 ≠ 0)).not_ge w

theorem binary_margin (h : 27 ≤ n) : n ^ 2 ≤ (n/2).choose 2 * 19 := by
  rw [Nat.choose_two_right]
  let m := n/2
  have t : 13 ≤ m := by unfold m; omega
  have a : n ≤ 2*m+1 := by unfold m; omega
  have b : m*(m-1)+m = m^2 := by
    rw [Nat.mul_sub_one,sq,Nat.sub_add_cancel (by nlinarith : m ≤ m*m)]
  change n^2 ≤ m*(m-1)/2*19
  have v : m*(m-1) ≤ 2*(m*(m-1)/2)+1 := by omega
  have r : 13*m ≤ m^2 := by nlinarith
  nlinarith [Nat.pow_le_pow_left a 2]

end QIso.Supplement.LinearModel
