import Quasigroup.Equivariant
import Quasigroup.ParameterBits

/-! Joint-extension alternative at the actual outer parameters.
This stops at the orbit/coordinate interface. Lifting a compatible
action back to points belongs to the local-to-global step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Probe FSize Entropy
universe u v
namespace ZScale
variable {n m z : ℕ}

theorem Ready.mass (h : Ready n z) (hm : 0 < m)
    (big : Real.logb 2 n / z ≤ Real.logb 2 m) : (n:ℝ)^density z ≤ m := by
  have ht : (0:ℝ) < z := by exact_mod_cast h.largeZ.pos
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.lowerN; omega)
  have e := Window.lg_ge h.lowerN
  have q : Real.logb 2 n * density z ≤ Real.logb 2 m := by
    rw [density,mul_one_div]
    exact (div_le_div_of_nonneg_left (by linarith) ht (by linarith : (z:ℝ) ≤ 4*z)).trans big
  have w := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) q
  rwa [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) hn,
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity : (0:ℝ) < m)] at w

end ZScale
open ZScale
namespace OrbitData
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M z : ℕ} (G : OrbitData P Ω (bound z) M)

abbrev accepts (A : Finset Ω) :=
  G.Allows A (z^12) (tupleLength (density z)) (B z) (neutral A (B z) (bound z))

abbrev Output (A : Finset Ω) (vy : VeblenYoung.{v}) :=
  Layout G A (z^12) (tupleLength (density z)) (depth z) vy

theorem positive_exit {n : ℕ} (vy : VeblenYoung.{v}) (ready : Ready n z)
    (sub : Fintype.card α ≤ n)
    (hm : 0 < A.card) (big : Real.logb 2 n / z ≤ Real.logb 2 A.card)
    (passed : G.accepts A) :
    ∃ L : G.Output A vy, L.U.other = neutral A (B z) (bound z) ∧
      P.Closed ↑L.extension ∧ Real.logb 2 n / (2*z) ≤ L.growth ∧
      Window.logOrder L.selected.V ≤ 2*L.growth ∧ Real.logb 2 L.prime ≤ 25*(z:ℝ) ∧
      (∀ d : L.selected.labels.Names, (L.U.H.generated L.embedding
        (L.picked.filter fun x => L.U.F.label x = d.val)).card ≤ M*2^(z^6)) ∧
      ∀ {β : Type u} [Fintype β] {Γ : Type v} [DecidableEq Γ] [Fintype Γ]
        {Q : Table β} {J : OrbitData Q Γ (bound z) M} {T : Finset Γ}
        (f : Correspondence G J A T), J.accepts T ∧
        (Parameters.pool (univ : Finset ↥T) (depth z) (bound z)).card ≤
          n^(8*10^15*z^3) ∧
        ∃ Z : J.Output T vy, f.Matches L Z ∧
          Z.ticket ∈ Parameters.pool univ (depth z) (bound z) := by
  obtain ⟨L,e⟩ := G.at_scale vy ready sub (ready.mass hm big) passed
  obtain ⟨gain,bits⟩ := L.matrix_charge ready big
  refine ⟨L,e,L.K1.1,gain,bits,L.prime_length ready.largeZ,L.small_batches ready.largeZ,?_⟩
  intro β _ Γ _ _ Q J T f
  have hc := lower ready.largeZ.pos
  have size := ready.largeZ.size
  obtain ⟨_,a,_,_⟩ := scale (depth z) (bound z)
  have cap := (FSize.large (by unfold ZScale.P; omega) size).2.1
  have fit : B z+3 ≤ z^12 := by unfold ZScale.P at cap; unfold B; omega
  have eq := Fintype.card_congr f.e
  have r : Fintype.card β ≤ n := eq ▸ sub
  obtain ⟨Z,m⟩ := f.equivariant L e (by omega) size ready.largeZ.enough
  exact ⟨(f.allows _ fit).mp passed,ZScale.pool_bound (G := J) T ready r,Z,m,Z.included⟩

end OrbitData
end QIso.Geometry
