import Quasigroup.Digits

/-!
# Marginal laws of the random masks

First draw t independent pairs. For any fixed choice of one entry
per pair the observations are still independent and identically
distributed. Each digit may use a different random choice vector.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Mask
open Law Prob
variable {G Ω : Type*} [AddCommGroup G] [Fintype Ω] {t P : ℕ}

abbrev Samples (Ω : Type*) (t : ℕ) := Fin t → Ω × Ω
abbrev Coeff (t P : ℕ) := Fin t → ZMod P
abbrev Trial (Ω : Type*) (t P : ℕ) := Samples Ω t × (Ω × Coeff t P)

def samples (μ : Law Ω) (t : ℕ) : Law (Samples Ω t) := (μ.prod μ).iid (Fin t)

def diff (Y : Ω → G) (w : Samples Ω t) (i : Fin t) := Y (w i).1 - Y (w i).2
def span (Y : Ω → G) (w : Samples Ω t) := generated (diff Y w)
def selected (Y : Ω → G) (s : Bool) (x : Ω × Ω) := if s then Y x.1 else Y x.2
def rowSum (Y : Ω → G) (s : Fin t → Bool) (w : Samples Ω t) :=
  ∑ i, selected Y (s i) (w i)

variable [NeZero P]

def trials (μ : Law Ω) (t P : ℕ) [NeZero P] : Law (Trial Ω t P) :=
  (samples μ t).prod (μ.prod (uniform (Coeff t P)))

def choices (c : Coeff t P) (i : ℕ) (j : Fin t) := (c j).val.testBit i
def first (Y : Ω → G) (i : ℕ) (w : Trial Ω t P) :=
  rowSum Y (choices w.2.2 i) w.1 + if i = 0 then Y w.2.1 else 0
def base (Y : Ω → G) (w : Trial Ω t P) := rowSum Y (fun _ => false) w.1
def digit (Y : Ω → G) (L : ℕ) (w : Trial Ω t P) (i : Fin (L+1)) :=
  first Y i.val w - base Y w

omit [Fintype Ω] [NeZero P] in
theorem digit_eq (Y : Ω → G) (L : ℕ) (w : Trial Ω t P) (i : Fin (L+1)) :
    digit Y L w i = (if i = 0 then Y w.2.1 else 0) +
      ∑ j, if (w.2.2 j).val.testBit i.val then diff Y w.1 j else 0 := by
  unfold digit first base rowSum
  rw [add_comm,add_sub_assoc,← sum_sub_distrib]
  simp only [Fin.val_eq_zero_iff]
  congr 1
  exact sum_congr rfl fun j _ => by
    simp only [choices,selected,diff,Bool.false_eq_true,if_false]
    split <;> simp

omit [Fintype Ω] in
theorem decode_trial (Y : Ω → G) (L : ℕ) (h : P ≤ 2^(L+1)) (w : Trial Ω t P) :
    digitMap (L+1) (digit Y L w) = Y w.2.1 + ∑ j, (w.2.2 j).val • diff Y w.1 j := by
  rw [funext (digit_eq Y L w)]
  exact decode L _ (fun j => (ZMod.val_lt _).trans_le h) _ _

variable [Fintype G]

omit [AddCommGroup G] in
theorem selected_law (μ : Law Ω) (Y : Ω → G) (s : Bool) :
    ofVar (μ.prod μ) (selected Y s) = ofVar μ Y := by
  apply of_eq.mpr
  cases s
  · exact fun f => μ.right_avg μ (f ∘ Y)
  · exact fun f => μ.left_avg μ (f ∘ Y)

theorem rowSum_law (μ : Law Ω) (Y : Ω → G) (s : Fin t → Bool) :
    ofVar (samples μ t) (rowSum Y s) = t • ofVar μ Y := by
  have h := sum_iid (μ.prod μ) t (fun i => selected Y (s i))
  simpa only [selected_law,sum_const,card_univ,Fintype.card_fin] using h

theorem base_law (μ : Law Ω) (Y : Ω → G) :
    ofVar (trials μ t P) (base Y) = t • ofVar μ Y := by
  refine Eq.trans ?_ (rowSum_law μ Y (t := t) (fun _ => false))
  exact of_eq.mpr fun f => (samples μ t).left_avg (μ.prod (uniform (Coeff t P)))
    (f ∘ rowSum Y (fun _ => false))

theorem conditional_first (μ : Law Ω) (Y : Ω → G) (i : ℕ) (s : Fin t → Bool) :
    ofVar ((samples μ t).prod μ)
      (fun w => rowSum Y s w.1 + if i = 0 then Y w.2 else 0) =
      (t + if i = 0 then 1 else 0 : ℕ) • ofVar μ Y := by
  change ofVar _ (plus (rowSum Y s) (fun x => if i = 0 then Y x else 0)) = _
  rw [← add_of,rowSum_law,add_smul]
  by_cases h : i = 0 <;> simp [h,zero_of]

theorem first_law (μ : Law Ω) (Y : Ω → G) (i : ℕ) :
    ofVar (trials μ t P) (first Y i) = (t + if i = 0 then 1 else 0 : ℕ) • ofVar μ Y := by
  refine Eq.trans ?_ (conditional_first μ Y i (t := t) (fun _ => false))
  apply of_eq.mpr
  intro f
  unfold trials
  rw [avg_last]
  refine Eq.trans ?_ ((uniform (Coeff t P)).avg_const _)
  apply avg_congr
  intro c
  have h := (conditional_first μ Y i (choices c i)).trans
    (conditional_first μ Y i (t := t) (fun _ => false)).symm
  exact (of_eq.mp h) f

end QIso.Entropy.Mask
