import Quasigroup.MarotiScales
import Quasigroup.MarotiIndex
import Quasigroup.MarotiValuation

/-! Pass from the order estimate to the actual composition cost. The alternating contribution is paid once per coordinate. For m below five the elementary five-bit bound suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.Maroti
open Equiv Subgroup Finset Diagonal
universe u v
variable {G : Type u} [Group G] [Finite G] {n r m : ℕ}

theorem big_power (D : ProductAction G n) (h : 5 ≤ D.m) :
    permWeight.total D.power.range ≤ (D.r:ℝ)*D.m := by
  let E := (MonoidHom.ofInjective D.embed).symm
  let A := ULift.{u} (Fin D.m)
  let L : Alt D.m ≃* alternatingGroup A := Equiv.ulift.symm.altCongrHom
  let f (i : Fin D.r) : D.power.range →* alternatingGroup A :=
    L.toMonoidHom.comp ((Pi.evalMonoidHom (fun _ : Fin D.r => Alt D.m) i).comp E.toMonoidHom)
  have detect (x : D.power.range) (t : ∀ i ∈ univ, f i x = 1) : x = 1 := by
    apply E.injective
    rw [map_one]
    ext1 i
    apply L.injective
    rw [Pi.one_apply,map_one]
    exact t i (mem_univ i)
  have mass (i : Fin D.r) : permWeight.total (f i).range = (D.m:ℝ) := by
    have onto : Function.Surjective (f i) := by
      intro y
      obtain ⟨x,e⟩ := E.surjective (fun _ => L.symm y)
      refine ⟨x,?_⟩
      change L (E x i) = y
      rw [e,L.apply_symm_apply]
    have card : Fintype.card A = D.m := by simp [A]
    rw [permWeight.congr ((MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr onto)).trans
      Subgroup.topEquiv),alt_perm_weight (by rwa [card] : 5 ≤ Fintype.card A),card]
  have b := Weight.subdirect (Weight.plus_positive omega_positive) univ f detect
  simpa only [mass, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using b

theorem small_power (D : ProductAction G n) (h : D.m ≤ 4) :
    permWeight.total D.power.range ≤ 5*(D.r:ℝ) := by
  have b := (alternatingGroup (Fin D.m)).card_le_card_group
  rw [Nat.card_perm,Nat.card_fin] at b
  have cap : Nat.card D.power.range ≤ 2^(5*D.r) := by
    rw [base_size D,pow_mul]
    exact Nat.pow_le_pow_left (b.trans ((Nat.factorial_le h).trans (by decide))) D.r
  refine ((perm_bits _).trans (binary cap)).trans ?_
  push_cast
  exact le_rfl

theorem power_cost (D : ProductAction G n) (h : 25 ≤ n) (d : Nat.card G ∣ n.factorial) :
    2*permWeight.total D.power.range ≤ 5*(n:ℝ) := by
  by_cases b : 5 ≤ D.m
  · have bound : 2*((D.r:ℝ)*D.m) ≤ 5*(n:ℝ) := by exact_mod_cast power_letters D b d
    linarith [big_power D b]
  · have c : 4*(D.r:ℝ) ≤ n := by exact_mod_cast (squares h D.degree).2
    linarith [small_power D (by omega),Nat.cast_nonneg (α := ℝ) D.r]

theorem product (D : ProductAction G n) (h : 25 ≤ n) (d : Nat.card G ∣ n.factorial) :
    permWeight.total G ≤ 4*((n:ℝ)-1) := by
  haveI := D.normal
  have split := permWeight.extension (QuotientGroup.mk' D.power.range)
    (QuotientGroup.mk'_surjective D.power.range)
  rw [QuotientGroup.ker_mk'] at split
  have card : Nat.card (G ⧸ D.power.range) ≤ 2^n := by
    rw [← index_eq_card]
    exact (index_size D).trans (Nat.pow_le_pow_right (by decide) (squares h D.degree).1)
  have c := (perm_bits _).trans (binary card)
  have large : (25:ℝ) ≤ n := by exact_mod_cast h
  linarith [power_cost D h d]

end QIso.Factors.Maroti

