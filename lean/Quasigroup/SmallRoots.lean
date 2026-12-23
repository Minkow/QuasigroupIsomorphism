import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Extract roots by small-degree calls and a single extended gcd.
The cyclicity argument proves a call is legal. No generator of the
cyclic group is supplied to the program. -/
set_option autoImplicit false
namespace QIso.SmallRoots
universe u
variable {G : Type u} [Group G]

def RootTest (b : ℕ) (root : ℕ → G → G) : Prop :=
  ∀ d x, 2 ≤ d → d ≤ b → (∃ y : G, y^d = x) → (root d x)^d = x

theorem legal [Finite G] [IsCyclic G] {c r d : ℕ}
    (size : Nat.card G = c*r) (dvd : d ∣ r) {x : G} (h : x^c = 1) : ∃ y : G, y^d = x := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff x a).mp (mem_powers_iff_mem_zpowers.mpr (ha x))
  have p : 0 < c := Nat.pos_of_mul_pos_right (size ▸ Nat.card_pos)
  have k : orderOf a ∣ c*n := orderOf_dvd_of_pow_eq_one (by rw [Nat.mul_comm,pow_mul,h])
  rw [orderOf_eq_card_of_forall_mem_zpowers ha,size] at k
  obtain ⟨m,hm⟩ := dvd.trans (Nat.dvd_of_mul_dvd_mul_left p k)
  exact ⟨a^m,by rw [← pow_mul,hm,Nat.mul_comm]⟩

def finish (c r : ℕ) (x : G) := x ^ Nat.gcdA r c

theorem finish_ok {c r : ℕ} (good : r.Coprime c) {x : G} (h : x^c = 1) :
    (finish c r x)^r = x := by
  have z := Nat.gcd_eq_gcd_ab r c
  rw [good.gcd_eq_one,Nat.cast_one] at z
  have e := congrArg (fun i : ℤ => x^i) z
  dsimp only at e
  rw [zpow_one,zpow_add,zpow_mul x (↑c),zpow_natCast,h,one_zpow,mul_one] at e
  unfold finish
  rw [← zpow_natCast,← zpow_mul,mul_comm]
  exact e.symm

def run (root : ℕ → G → G) (a : ℕ) : ℕ → ℕ → ℕ → G → G × List ℕ
  | 0, c, r, x => (finish c r x,[])
  | n+1, c, r, x =>
    let d := r.gcd a
    if d = 1 then (finish c r x,[])
    else
      let t := run root a n (c*d) (r/d) (root d x)
      (t.1,d::t.2)

end QIso.SmallRoots
