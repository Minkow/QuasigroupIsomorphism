import Quasigroup.ForecastConfig

/-! Produce the required input and output order bounds directly from the tuple. The supplied annihilator of the input also kills every dual output. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : A ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]

scoped instance rowSpace {G : Type w} [AddCommGroup G] [Fintype G] {n : ℕ}
    [NeZero n] [Module (ZMod n) G] : Fintype (G →+ ZMod n) :=
  Fintype.ofEquiv (Dual G) Shifts.coordinates

omit [Fintype A] [∀ i, Fintype (V i)] in
theorem generates : Cluster.Generates (put a) :=
  fun x => ⟨fun j => get a j x,total a x⟩

omit [Fintype A] [Fintype I] [∀ i, Fintype (V i)] in
theorem injects (i : I) : Function.Injective (put a i) :=
  Function.LeftInverse.injective (same a i : Function.LeftInverse (get a i) (put a i))

include a in
theorem cards (size : Fintype.card I ≤ T) (slots : ∀ i, Fintype.card (V i) ≤ 2^d) :
    Fintype.card A ≤ 2^(d*T) := by
  rw [Fintype.card_congr a.toEquiv,Fintype.card_pi]
  apply (prod_le_prod' (fun i _ => slots i)).trans
  rw [prod_const,card_univ,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ size)

include a in
omit [Fintype I] in
theorem output_count (i : I) :
    Fintype.card (V i →+ ZMod (p i)) ≤ Fintype.card A := by
  rw [Shifts.row_count]
  exact Fintype.card_le_of_injective _ (injects a i)

variable {n : ℕ} [NeZero n] [Module (ZMod n) A]

include a in
omit [NeZero n] [Fintype I] [Fintype A] [∀ i, Fintype (V i)] [∀ i, Module (ZMod (p i)) (V i)] in
theorem kills (i : I) (x : A × (V i →+ ZMod (p i))) : n • x = 0 := by
  apply Prod.ext
  · exact Sym.zmod_zero _
  apply AddMonoidHom.ext
  intro y
  change n • x.2 y = 0
  rw [← map_nsmul]
  have h : n • y = 0 := (injects a i) (by rw [map_nsmul,Sym.zmod_zero,map_zero])
  rw [h,map_zero]

end QIso.Forecast

