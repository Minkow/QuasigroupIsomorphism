import Quasigroup.SmallRoots

/-! The parameter c grows by exactly the factor removed from r.
It always divides a power of the original subgroup order a. -/
set_option autoImplicit false
namespace QIso.SmallRoots
universe u
variable {G : Type u} [Group G]

variable [Finite G] [IsCyclic G]

def Valid (b n r : ℕ) (x : G) (t : G × List ℕ) :=
  t.1 ^ r = x ∧ t.2.length ≤ n ∧ ∀ d ∈ t.2, 2 ≤ d ∧ d ≤ b

theorem chain {b a : ℕ} {root : ℕ → G → G} (check : RootTest b root)
    (n : ℕ) {r c : ℕ} (size : Nat.card G = c*r) (fuel : r < 2^(n+1))
    (small : r.gcd a ≤ b) (smooth : ∃ t, c ∣ a^t) (x : G) (h : x^c = 1) :
    Valid b n r x (run root a n c r x) := by
  induction n generalizing r c x with
  | zero =>
    have p : 0 < r := Nat.pos_of_mul_pos_left (size ▸ Nat.card_pos)
    have u : r = 1 := by norm_num at fuel; omega
    rw [run]
    exact ⟨finish_ok (by simp [u]) h,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := smooth
    let d := r.gcd a
    rw [run]
    dsimp only
    by_cases stop : d = 1
    · rw [if_pos stop]
      have co : r.Coprime a := stop
      exact ⟨finish_ok ((co.pow_right t).of_dvd_right ht) h,Nat.zero_le _,by simp⟩
    rw [if_neg stop]
    have dr : d ∣ r := Nat.gcd_dvd_left _ _
    have da : d ∣ a := Nat.gcd_dvd_right _ _
    have p : 0 < r := Nat.pos_of_mul_pos_left (size ▸ Nat.card_pos)
    have k : 2 ≤ d := by have := Nat.pos_of_dvd_of_pos dr p; omega
    have eq := check d x k small (legal size dr h)
    have size' : Nat.card G = (c*d)*(r/d) := by
      rw [Nat.mul_assoc,Nat.mul_div_cancel' dr,← size]
    have fuel' : r/d < 2^(n+1) := by
      have w : 2*(r/d) ≤ r := (Nat.mul_le_mul_right _ k).trans (Nat.mul_div_cancel' dr).le
      rw [pow_succ] at fuel
      omega
    have small' : (r/d).gcd a ≤ b := by
      have dvd : r/d ∣ r := ⟨d,(Nat.div_mul_cancel dr).symm⟩
      exact (Nat.le_of_dvd (by omega : 0 < d) (Nat.gcd_dvd_gcd_of_dvd_left a dvd)).trans small
    have smooth' : ∃ j, c*d ∣ a^j := ⟨t+1,by rw [pow_succ]; exact Nat.mul_dvd_mul ht da⟩
    have h' : root d x ^ (c*d) = 1 := by rw [Nat.mul_comm,pow_mul,eq,h]
    obtain ⟨ans,len,all⟩ := ih size' fuel' small' smooth' _ h'
    let q := run root a n (c*d) (r/d) (root d x)
    change q.1^r = x ∧ (d::q.2).length ≤ n+1 ∧ ∀ e ∈ d::q.2, 2 ≤ e ∧ e ≤ b
    refine ⟨?_,Nat.succ_le_succ len,?_⟩
    · calc
        q.1^r = (q.1^(r/d))^d := by rw [← pow_mul,Nat.div_mul_cancel dr]
        _ = x := (congrArg (· ^ d) ans).trans eq
    intro e mem
    rcases List.mem_cons.mp mem with rfl | he
    · exact ⟨k,small⟩
    exact all e he

end QIso.SmallRoots
