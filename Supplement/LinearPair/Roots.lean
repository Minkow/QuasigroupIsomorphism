import Supplement.LinearPair.Diagonal

/-!
# A large cyclic subgroup in any nontrivial image of SL

If a diagonal power disappears in the quotient, its conjugation
on an elementary subgroup must have multiplier one or kill that
whole subgroup. We use one surviving subgroup. No rank assumption
or assertion of simplicity is needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j : N} {π : SpecialLinearGroup N K →* T}

theorem root (p : π.ker ≠ ⊤) : ∃ (i j : N) (e : i ≠ j) (x : K), π (move K e x) ≠ 1 := by
  by_contra! h
  exact p (generated h)

theorem diagonal_action {d : N → K} {g : SpecialLinearGroup N K}
    (t : g.val = _root_.Matrix.diagonal d) (e : i ≠ j) (x a : K) (h : d i = a * d j) :
    g * move K e x = move K e (a*x) * g := by
  apply Subtype.ext
  ext r c
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,t,
    _root_.Matrix.diagonal_mul,_root_.Matrix.mul_diagonal]
  by_cases p : i = r ∧ j = c
  · obtain ⟨rfl,rfl⟩ := p
    simp [move,_root_.Matrix.transvection,e,h]
    ring
  simp only [move,_root_.Matrix.transvection,_root_.Matrix.add_apply,
    _root_.Matrix.single_apply_of_ne i j _ r c p,add_zero,_root_.Matrix.one_apply]
  split
  · subst c; simp
  simp

theorem detected {g : SpecialLinearGroup N K} {d : N → K}
    (t : g.val = _root_.Matrix.diagonal d) (k : π g = 1) (e : i ≠ j) {x : K}
    (v : π (move K e x) ≠ 1) {a : K} (h : d i = a * d j) : a = 1 := by
  by_contra n
  let b := x / (a-1)
  have s := congrArg π (diagonal_action t e b a h)
  rw [map_mul,map_mul,k,one_mul,mul_one] at s
  have z : a*b = b+x := by
    have r : (a-1)*b = x := mul_div_cancel₀ _ (sub_ne_zero.mpr n)
    rw [sub_mul,one_mul] at r
    exact (sub_eq_iff_eq_add'.mp r)
  rw [z,←Steinberg.add_move,map_mul] at s
  exact v (mul_left_cancel (s.symm.trans (mul_one _).symm))

variable [Finite K] [Finite T]

theorem long_element (p : π.ker ≠ ⊤) : ∃ t : T, Nat.card K - 1 ≤ 2 * orderOf t := by
  obtain ⟨i,j,e,x,v⟩ := root p
  obtain ⟨a,r⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  obtain ⟨g,_,t⟩ := contains_pair (H := ⊤) (fun _ _ _ _ => trivial) e a.ne_zero
  let m := orderOf (π g)
  have l : (g^m).val = _root_.Matrix.diagonal ((balance i j (a : K))^m) := by
    rw [SpecialLinearGroup.coe_pow,t,_root_.Matrix.diagonal_pow]
  have k : π (g^m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  have h : ((a : K)^m)^2 = 1 := by
    apply detected l k e v
    simp only [Pi.pow_apply,balance,ite_true,if_neg e.symm,inv_pow]
    rw [sq,mul_inv_cancel_right₀ (pow_ne_zero m a.ne_zero)]
  have u : a^(2*m) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Nat.mul_comm,pow_mul]
    exact h
  rw [Nat.card_units] at r
  exact ⟨π g,r.ge.trans (orderOf_le_of_pow_eq_one
    (Nat.mul_pos (by decide) (orderOf_pos _)) u)⟩

omit [Finite T] in
theorem image_order (surj : Function.Surjective π) :
    Nat.card T ≤ Nat.card K ^ (Fintype.card N ^ 2) := by
  let f (g : SpecialLinearGroup N K) : N → N → K := g.val
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (_root_.Matrix.ext fun i j => congrFun (congrFun e i) j)
  have t := (Nat.card_le_card_of_surjective π surj).trans (Nat.card_le_card_of_injective _ inj)
  rwa [Nat.card_fun,Nat.card_fun,←pow_mul,Nat.card_eq_fintype_card (α := N),←sq] at t

end QIso.Supplement.SL
