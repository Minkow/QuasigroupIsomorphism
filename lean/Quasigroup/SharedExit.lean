import Quasigroup.SharedMaps

/-! A rank loss and a long independent evaluation still give exits when the target menus are supplied separately for each matrix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Numbering Numbering.Paper Cluster
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    [Fintype X] [Fintype U]
    (H : Finset J) (h : Fits T d r η) (cap : H.card ≤ 2^prefixBits T)
    (small : k ≤ matrixBits T)
    (prime : p ≤ 2^T) (inputs : Fintype.card U ≤ 2^d)
    (quiet : ¬ Thinning.Images p d η (action D H b))
    (u : ∀ i, Narrow D k (result a b (F i)))

include h cap small quiet u

include prime in
theorem no_low (size : n ≤ r) (c : Fin n → ZMod p)
    (ne : combo (ZMod p) F c ≠ 0) (v : volume (combo (ZMod p) F c) ≤ cutoff p d) :
    False := by
  obtain ⟨x,_,z⟩ := witness (Palette.all _) ne
  obtain ⟨S,bnd,ok⟩ := total H (fun j => low a b (combine a b u c j) v x)
  have d₁ : (S.card:ℝ) < 2^(η*d) := by
    refine lt_of_le_of_lt ?_ (point_budget h prime size)
    exact Nat.cast_le.mpr (bnd.trans (Nat.mul_le_mul cap (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _))))
  have d₂ : (1:ℝ) ≤ η*d :=
    (show (1:ℝ) ≤ r by exact_mod_cast h.positive).trans (small_length h)
  apply quiet
  refine Panel.independent _ (S.image fun y => fun _ : Fin 1 => y) le_rfl
    (by simpa using d₂) (Forecast.solitary z) ?_ ?_
  · refine (Nat.cast_le.mpr card_image_le).trans (d₁.le.trans ?_)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  rintro _ ⟨e,i,rfl⟩
  exact mem_image_of_mem _ (ok e i)

include inputs in
theorem no_long (length : n = r) (v : Strong (ZMod p) F (cutoff p d)) : False := by
  subst n
  have w := usable h (Fact.out : p.Prime).two_le
  obtain ⟨x,z⟩ := realizes v (by rw [ZMod.card]; exact w.2)
  obtain ⟨S,bnd,ok⟩ := total H (many a b u x)
  have d₁ : (S.card:ℝ) < 2^(2*η*d*r) := by
    refine lt_of_le_of_lt ?_ (long_budget h)
    exact Nat.cast_le.mpr (bnd.trans (Nat.mul_le_mul cap (Nat.mul_le_mul inputs
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) small) _))))
  apply quiet
  refine Panel.independent _ S h.positive (small_length h) z d₁.le ?_
  rintro _ ⟨e,i,rfl⟩
  exact ok e i

end QIso.Shared

