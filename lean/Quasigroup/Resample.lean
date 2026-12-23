import Quasigroup.Cube

/-! Resampling one grid entry. Only one coordinate of each of three independent
arrays is replaced. Every other cell omits at least one fresh variable. -/
namespace QIso.Fourier
open Finset Function
noncomputable section

abbrev Triple (A : Type*) := A × A × A
abbrev Arrays (I G : Type*) := Triple (I → G)
variable {I G : Type*} [DecidableEq I]

def resample (a : Arrays I G) (i : Triple I) (t : Triple G) : Arrays I G :=
  (update a.1 i.1 t.1, update a.2.1 i.2.1 t.2.1, update a.2.2 i.2.2 t.2.2)

def exchange (i : Triple I) (q : Arrays I G × Triple G) : Arrays I G × Triple G :=
  (resample q.1 i q.2, (q.1.1 i.1, q.1.2.1 i.2.1, q.1.2.2 i.2.2))

theorem exchange_twice (i : Triple I) : Involutive (exchange (G := G) i) := by
  rintro ⟨⟨x,y,z⟩,a,b,c⟩
  simp [exchange, resample]

theorem resample_mean [Fintype I] [Fintype G] [Nonempty G] (i : Triple I)
    (F : Arrays I G → ℝ) :
    mean F = mean (fun a => mean (fun t => F (resample a i t))) := by
  let e := (exchange_twice (G := G) i).toPerm
  have h := mean_comp e (fun q => F q.1)
  rw [mean_prod (fun q : Arrays I G × Triple G => F q.1), mean_prod] at h
  simp only [mean_const] at h
  exact h.symm

def Separated (F : Triple G → ℝ) : Prop :=
  ∃ A B C : G → G → ℝ, (∀ y z, |A y z| ≤ 1) ∧ (∀ x z, |B x z| ≤ 1) ∧
    (∀ x y, |C x y| ≤ 1) ∧ ∀ x y z, F (x,y,z) = A y z * B x z * C x y

theorem Separated.one : Separated (fun _ : Triple G => 1) :=
  ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, by simp⟩

theorem Separated.mul {F H : Triple G → ℝ} (hF : Separated F) (hH : Separated H) :
    Separated (fun t => F t * H t) := by
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := hF
  obtain ⟨D,E,K,hD,hE,hK,hk⟩ := hH
  have h (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  exact ⟨fun y z => A y z * D y z, fun x z => B x z * E x z, fun x y => C x y * K x y,
    fun _ _ => h _ _ (hA _ _) (hD _ _), fun _ _ => h _ _ (hB _ _) (hE _ _),
    fun _ _ => h _ _ (hC _ _) (hK _ _), fun x y z => by simp only [he,hk]; ring⟩

theorem Separated.prod {J : Type*} (s : Finset J) (v : J → Triple G → ℝ)
    (h : ∀ j ∈ s, Separated (v j)) : Separated (fun t => ∏ j ∈ s, v j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Separated.one (G := G))
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    exact (h _ (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

variable [AddCommGroup G]

def cell (a : Arrays I G) (j : Triple I) := a.1 j.1 + a.2.1 j.2.1 + a.2.2 j.2.2

theorem hit (a : Arrays I G) (i : Triple I) (t : Triple G) :
    cell (resample a i t) i = t.1 + t.2.1 + t.2.2 := by simp [cell, resample]

theorem miss (a : Arrays I G) {i j : Triple I} (hne : j ≠ i)
    {w : G → ℝ} (hw : ∀ x, |w x| ≤ 1) :
    Separated (fun t => w (cell (resample a i t) j)) := by
  have ho : ∀ _ _ : G, |(1:ℝ)| ≤ 1 := by simp
  by_cases hx : j.1 = i.1
  · by_cases hy : j.2.1 = i.2.1
    · have hz : j.2.2 ≠ i.2.2 := fun h => hne (Prod.ext hx (Prod.ext hy h))
      exact ⟨fun _ _ => 1, fun _ _ => 1, fun x y => w (x + y + a.2.2 j.2.2), ho, ho,
        fun _ _ => hw _, fun x y z => by simp [cell, resample, hx, hy, hz]⟩
    · exact ⟨fun _ _ => 1, fun x z => w (x + a.2.1 j.2.1 + update a.2.2 i.2.2 z j.2.2),
        fun _ _ => 1, ho, fun _ _ => hw _, ho,
        fun x y z => by simp [cell, resample, hx, hy]⟩
  · exact ⟨fun y z => w (a.1 j.1 + update a.2.1 i.2.1 y j.2.1 + update a.2.2 i.2.2 z j.2.2),
      fun _ _ => 1, fun _ _ => 1, fun _ _ => hw _, ho, ho,
      fun x y z => by simp [cell, resample, hx]⟩

variable [Fintype G]

def liftR (f : G → ℝ) : G → ℂ := fun x => f x

theorem Separated.box {F : Triple G → ℝ} (hF : Separated F)
    (u : G → ℝ) {r : ℝ} (hr : 0 ≤ r) (hc : cube (liftR u) ≤ r^8) :
    |mean (fun t => u (t.1+t.2.1+t.2.2) * F t)| ≤ r := by
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := hF
  have h (V : G → G → ℝ) (hv : ∀ x y, |V x y| ≤ 1) (x : G) : Small (liftR (V x)) := by
    intro y
    rw [liftR, Complex.norm_real, Real.norm_eq_abs]
    exact hv x y
  have ht := (box_three (liftR u) (h A hA) (h B hB) (h C hC)).trans hc
  have hm : Complex.ofReal (mean (fun t => u (t.1+t.2.1+t.2.2) * F t)) =
      tri (liftR u) (fun x => liftR (A x)) (fun x => liftR (B x)) (fun x => liftR (C x)) := by
    rw [mean_prod, coe_mean, tri]
    refine mean_congr fun x => ?_
    rw [mean_prod, coe_mean]
    refine mean_congr fun y => ?_
    rw [coe_mean]
    exact mean_congr fun z => by simp only [liftR, he, Complex.ofReal_mul]; ring
  rw [← hm, Complex.norm_real, Real.norm_eq_abs] at ht
  exact le_of_not_gt fun hh => (not_lt_of_ge ht) (pow_lt_pow_left₀ hh hr (by decide))

end
end QIso.Fourier
