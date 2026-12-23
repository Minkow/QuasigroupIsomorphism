import Quasigroup.AssemblyRank
import Quasigroup.AssemblyCard

/-! Convert image cardinality to the normalized kernel bound used by both Fourier estimates. Rounding the half exponent down is safe. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
open Cluster Predictor
variable {n : I → I → ℕ}
  (B : ∀ i j, Fin (n i j) → V j →+ (V i →+ ZMod (p i)))
variable {g T r : ℕ}

def radius (g : ℕ) := ((2:ℝ)^(g/2))⁻¹

theorem concentration [Fintype A] (F : Form A) (h : 2^g ≤ volume F) :
    density (fun x => F x = 0) ≤ (radius g)^2 := by
  let k := (univ.filter fun x => F x = 0).card
  have a : 2^(g/2*2)*k ≤ Fintype.card A := by
    rw [← kernel F]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : g/2*2 ≤ g)).trans h)
  rw [density_card,radius,inv_pow,← pow_mul,← one_div]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  rw [one_mul,mul_comm]
  exact_mod_cast a

theorem large [Fintype A] [∀ i, Fintype (V i)]
    (h : Spans e p M B) (q : StrongBlocks p B g) :
    IsLarge (group e p M) (radius g) :=
  fun F m z => concentration F (high e p M B h q F m z)

omit [Fintype I] [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)] in
theorem unique [∀ i, Fintype (V i)] (q : StrongBlocks p B g)
    (pos : 0 < g) (i j : I) : Function.Injective (combo (ZMod (p i)) (B i j)) := by
  apply Numbering.inject (q i j)
  have k := Nat.pow_le_pow_right (Fact.out : (p i).Prime).pos pos
  rw [pow_one] at k
  have u := (Fact.out : (p i).Prime).two_le
  omega

omit [Fintype I] in
theorem exact_code [∀ i, Fintype (V i)] (q : StrongBlocks p B g) (pos : 0 < g)
    {F : Form A} {c c' : Code p n} (a : Names e p B F c) (b : Names e p B F c') :
    c = c' := by
  funext i j
  exact unique p B q pos i j ((a i j).symm.trans (b i j))

end QIso.Assembly

