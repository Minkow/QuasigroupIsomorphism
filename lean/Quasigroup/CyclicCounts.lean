import Quasigroup.CyclicDual

/-! Recovering a complete colouring from all aperiodic count strings.
The proof reuses Fourier inversion. There are no numerical Fourier tests. -/
namespace QIso.Shifts
open Finset QIso.Fourier
open scoped ComplexConjugate
noncomputable section
variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] {n : ℕ} [NeZero n]

def Periodic {Y : Type*} (F : G → Y) : Prop := ∃ d, d ≠ 0 ∧ ∀ j, F (j+d) = F j

def Align {Y : Type*} (F T : G → Y) (b : G) := ∀ j, F (j+b) = T j

theorem unique {Y : Type*} {F T : G → Y} (hn : ¬ Periodic F) {a b : G}
    (ha : Align F T a) (hb : Align F T b) : a = b := by
  by_contra h
  apply hn
  refine ⟨a-b,sub_ne_zero.mpr h, fun j => ?_⟩
  rw [show j+(a-b) = j-b+a by abel, ha, ← hb, sub_add_cancel]

theorem shifted {Y : Type*} {F T F' : G → Y} {a b e : G}
    (ha : Align F T a) (hb : Align F' T b) (hp : ¬ Periodic F') :
    (∀ j, F' (j+e) = F j) ↔ b = a+e := by
  constructor
  · intro h
    exact unique hp hb (fun j => by rw [← add_assoc, h, ha])
  · rintro rfl j
    have h := (hb (j-a)).trans (ha (j-a)).symm
    rwa [← add_assoc,sub_add_cancel] at h

def frequency (F : ZMod n → ℤ) : ℂ :=
  ∑ j, (F j : ℂ) * conj (primitive n j)

theorem periodic_zero {F : ZMod n → ℤ} (h : Periodic F) : frequency F = 0 := by
  obtain ⟨d,hd,h⟩ := h
  have ht : frequency F * conj (primitive n d) = frequency F := by
    rw [frequency,sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight d) _ _ fun j => by
      simp only [Equiv.coe_addRight, h, AddChar.map_add_eq_mul, map_mul, mul_assoc]
  have he : conj (primitive n d) ≠ 1 := fun e => hd ((primitive_faithful d).mp
    (by simpa using congrArg (conj : ℂ → ℂ) e))
  exact (mul_eq_zero.mp (show frequency F * (conj (primitive n d)-1) = 0 by
    rw [mul_sub,ht,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr he)

variable [Fintype A]

def counts (f : A → ℤ) (φ : A →+ ZMod n) (j : ZMod n) : ℤ :=
  ∑ x, if φ x = j then f x else 0

theorem count_sum (f : A → ℤ) (φ : A →+ ZMod n) (w : ZMod n → ℂ) :
    (∑ j, (counts f φ j : ℂ) * w j) = ∑ x, (f x : ℂ) * w (φ x) := by
  simp only [counts, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul, ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [NeZero n] in
theorem count_transport (f g : A → ℤ) (e : Equiv.Perm A) (φ ψ : A →+ ZMod n) (t : ZMod n)
    (he : ∀ x, ψ (e x) = φ x + t) (hf : ∀ x, g (e x) = f x) (j : ZMod n) :
    counts g ψ (j+t) = counts f φ j := by
  symm
  exact Fintype.sum_equiv e _ _ fun x => by simp [he,hf]

variable [Module (ZMod n) A]

theorem read_char (f : A → ℤ) (χ : Dual A) :
    hat (fun x => (f x : ℂ)) χ = frequency (counts f (row n χ)) / Fintype.card A := by
  rw [hat, mean, frequency, count_sum]
  simp only [eval_row]

/-- It suffices to compare the whole strings for the nonperiodic rows.
For the other rows the two periods are allowed to be different. -/
theorem reconstruct (f g : A → ℤ)
    (h : ∀ φ : A →+ ZMod n, counts f φ = counts g φ ∨
      (Periodic (counts f φ) ∧ Periodic (counts g φ))) : f = g := by
  have he (χ : Dual A) : hat (fun x => (f x : ℂ)) χ = hat (fun x => (g x : ℂ)) χ := by
    rw [read_char (n := n),read_char (n := n) g]
    rcases h (row n χ) with h|⟨a,b⟩
    · rw [h]
    · rw [periodic_zero a,periodic_zero b]
  funext x
  apply Int.cast_injective (α := ℂ)
  rw [← inversion (fun t => (f t : ℂ)) x, ← inversion (fun t => (g t : ℂ)) x]
  exact sum_congr rfl fun χ _ => by rw [he]

/-- One coordinate for each actual colour. The period required by the
algorithm is a common period for all coordinates, which is sufficient. -/
theorem recover_colour {Y : Type*} [DecidableEq Y] (f g : A → Y)
    (h : ∀ y, ∀ φ : A →+ ZMod n,
      let F := counts (fun x => if f x = y then 1 else 0) φ
      let T := counts (fun x => if g x = y then 1 else 0) φ
      F = T ∨ Periodic F ∧ Periodic T) : f = g := by
  funext x
  have he := congrFun (reconstruct (n := n) _ _ (h (f x))) x
  by_contra hn
  simp [Ne.symm hn] at he

end
end QIso.Shifts
