import Quasigroup.Entropy
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Information calculus on finite supports. Atoms of mass zero are omitted
from the sample space. Labels, conditioning, and independent products are
actual functions, not formal entropy variables. -/
namespace QIso.Entropy
open Finset
open scoped Classical
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

namespace Law
variable {Ω Δ A B C D : Type*} [Fintype Ω] [Fintype Δ] (μ : Law Ω)

def avg (f : Ω → ℝ) := ∑ x, μ.p x * f x
def atMass (X : Ω → A) := mass μ.p (Setoid.ker X)
def ent (X : Ω → A) := H μ.p (Setoid.ker X)
def joint (X : Ω → A) (Y : Ω → B) := μ.ent (fun x => (X x,Y x))
def cond (X : Ω → A) (Y : Ω → B) := μ.joint X Y - μ.ent Y
def info (X : Ω → A) (Y : Ω → B) := μ.ent X - μ.cond X Y

def Determines (X : Ω → A) (Y : Ω → B) := ∀ x y, X x = X y → Y x = Y y

include μ in
theorem nonempty : Nonempty Ω := by
  by_contra h
  haveI : IsEmpty Ω := not_nonempty_iff.mp h
  have ht := μ.total
  simp at ht

@[simp] theorem avg_const (r : ℝ) : μ.avg (fun _ => r) = r := by rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_congr {f g : Ω → ℝ} (he : ∀ x, f x = g x) : μ.avg f = μ.avg g :=
  congrArg μ.avg (funext he)

theorem avg_mono {f g : Ω → ℝ} (he : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (μ.pos x).le

theorem avg_bound {f : Ω → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono h).trans_eq (μ.avg_const _)

theorem avg_add (f g : Ω → ℝ) : μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) : μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (r : ℝ) (f : Ω → ℝ) : μ.avg (fun x => r * f x) = r * μ.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem atom (X : Ω → A) (x : Ω) :
    μ.atMass X x = ∑ y, if X x = X y then μ.p y else 0 := by
  unfold atMass mass
  apply sum_congr rfl
  intro y _
  simp [Setoid.ker_def]

theorem atom_pos (X : Ω → A) (x : Ω) : 0 < μ.atMass X x :=
  mass_pos _ _ μ.pos _

theorem atom_mono {X : Ω → A} {Y : Ω → B} (h : Determines X Y) (x : Ω) :
    μ.atMass X x ≤ μ.atMass Y x := by
  rw [atom, atom]
  refine sum_le_sum fun y _ => ?_
  by_cases he : X x = X y
  · rw [if_pos he, if_pos (h _ _ he)]
  · rw [if_neg he]
    split <;> [exact (μ.pos _).le; exact le_rfl]

theorem formula (X : Ω → A) :
    μ.ent X = - μ.avg (fun x => Real.log (μ.atMass X x)) / Real.log 2 := rfl

theorem mono {X : Ω → A} {Y : Ω → B} (h : Determines X Y) : μ.ent Y ≤ μ.ent X := by
  rw [formula, formula]
  exact div_le_div_of_nonneg_right (neg_le_neg (μ.avg_mono fun x =>
    Real.log_le_log (μ.atom_pos _ _) (μ.atom_mono h x))) (Real.log_pos (by norm_num)).le

theorem change {X : Ω → A} {Y : Ω → B} (h : ∀ x y, X x = X y ↔ Y x = Y y) :
    μ.ent X = μ.ent Y :=
  le_antisymm (μ.mono fun x y => (h x y).mpr) (μ.mono fun x y => (h x y).mp)

@[simp] theorem constant (a : A) : μ.ent (fun _ => a) = 0 := by
  simp [formula, atom, μ.total]

theorem ent_nonneg (X : Ω → A) : 0 ≤ μ.ent X :=
  (μ.constant ()).symm.le.trans (μ.mono fun _ _ _ => rfl)

theorem swap (X : Ω → A) (Y : Ω → B) : μ.joint X Y = μ.joint Y X :=
  μ.change fun _ _ => by simp only [Prod.mk.injEq, and_comm]

theorem redundant {X : Ω → A} {Y : Ω → B} (h : Determines X Y) :
    μ.joint X Y = μ.ent X :=
  μ.change fun x y => by simp only [Prod.mk.injEq]; exact and_iff_left_of_imp (h x y)

theorem submod {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : Determines X Z) (hY : Determines Y Z) :
    μ.joint X Y + μ.ent Z ≤ μ.ent X + μ.ent Y :=
  submodular _ _ _ _ _ μ.pos (fun x y => Iff.of_eq (Prod.mk.injEq (X x) (Y x) (X y) (Y y))) hX hY

theorem subadd (X : Ω → A) (Y : Ω → B) : μ.joint X Y ≤ μ.ent X + μ.ent Y := by
  have h := μ.submod (X := X) (Y := Y) (Z := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rwa [constant, add_zero] at h

theorem cond_bounds (X : Ω → A) (Y : Ω → B) : 0 ≤ μ.cond X Y ∧ μ.cond X Y ≤ μ.ent X :=
  ⟨sub_nonneg.mpr (μ.mono fun _ _ h => congrArg Prod.snd h), sub_le_iff_le_add.mpr (μ.subadd _ _)⟩

theorem cond_decreases (X : Ω → A) {Y : Ω → B} {Z : Ω → C} (h : Determines Y Z) :
    μ.cond X Y ≤ μ.cond X Z := by
  have ht := μ.submod (X := fun w => (X w,Z w)) (Y := Y) (Z := Z)
    (fun _ _ h => congrArg Prod.snd h) h
  have he : μ.joint (fun w => (X w,Z w)) Y = μ.joint X Y := by
    refine μ.change fun x y => ?_
    simp only [Prod.mk.injEq]
    exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1,h _ _ a.2⟩,a.2⟩⟩
  rw [he] at ht
  unfold cond joint
  unfold joint at ht
  linarith

theorem info_symm (X : Ω → A) (Y : Ω → B) : μ.info X Y = μ.info Y X := by
  unfold info cond
  rw [swap]
  ring

theorem data_processing (X : Ω → A) {Y : Ω → B} {Z : Ω → C} (h : Determines Y Z) :
    μ.info X Z ≤ μ.info X Y := sub_le_sub_left (μ.cond_decreases X h) _

/-- A general form of the entropy triangle. D is readable from U and V,
and from T. The residual uncertainty given T is kept explicitly. -/
theorem triangle_core (U : Ω → A) (V : Ω → B) (T : Ω → C) (Z : Ω → D)
    (hz : Determines (fun x => (U x,V x)) Z) (ht : Determines T Z) :
    μ.ent Z + μ.cond (fun x => (U x,V x)) T ≤ μ.ent U + μ.ent V := by
  have h := μ.cond_decreases (fun x => (U x,V x)) ht
  unfold cond at h
  rw [μ.redundant hz] at h
  unfold cond
  exact (add_le_of_le_sub_left h).trans (μ.subadd U V)

end Law
end
end QIso.Entropy
