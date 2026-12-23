import Quasigroup.NumberCombined
import Quasigroup.ThinningLists
import Quasigroup.ForecastSingle

/-! Translate either nonbasis outcome of a matrix scan into a uniform independent tuple. The input point of a low-image difference is fixed once on the source. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Numbering Numbering.Paper
universe u v w i s t j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) Y] [Module (ZMod p) V]
  {r n T d : ℕ} {η : ℝ}
  {J : Type i} (P : Finset J) (A : List (X →+ Y)) (D : J → Finset (U →+ V))
  (h : Fits T d r η)

def maps (b : Y ≃+ V) := ∃ j ∈ P, ∃ a : X ≃+ U, Corresponds a b A (D j)

theorem independent {R : Y ≃+ V → Prop} (v : Fin n → Y) (Z : Finset (Fin n → V))
    (pos : 1 ≤ n) (small : (n:ℝ) ≤ η*d) (free : LinearIndependent (ZMod p) v)
    (num : (Z.card:ℝ) ≤ 2^(2*η*d*n)) (cover : ∀ b, R b → b ∘ v ∈ Z) :
    Thinning.Images p d η R := by
  let M := Z.filter (fun y => LinearIndependent (ZMod p) y)
  refine ⟨n,v,M,pos,small,free,(Nat.cast_le.mpr (card_filter_le _ _)).trans num,
    fun _ y => (mem_filter.mp y).2,fun b m =>
      mem_filter.mpr ⟨cover b m,eval_move b free⟩⟩

attribute [local instance] Interpolate.homEq
variable [Fintype X] [Fintype U] [DecidableEq Y] [DecidableEq V]
  {xs : List X} {q : Reply X Y (ZMod p)}

include h in
theorem deliver (charge : Charged P D xs A T d r η q)
    (exit : ∀ n B, q ≠ .basis n B) : Thinning.Images p d η (maps P A D) := by
  cases q with
  | basis n B => exact (exit n B rfl).elim
  | full n F =>
    obtain ⟨a,b,c,x,_,y,v⟩ := charge
    refine independent _ _ a b y c.le ?_
    rintro g ⟨j,m,e,u⟩
    exact v j m e g u
  | low n F c =>
    obtain ⟨num,x,_,t,v⟩ := charge
    have b : (1:ℝ) ≤ η*d := (show (1:ℝ) ≤ r by exact_mod_cast h.positive).trans (small_length h)
    let Z := shortImages P D A.toFinset.card c (cutoff p d)
    refine independent _ (Z.image (fun y => fun _ : Fin 1 => y)) le_rfl
      (by simpa using b) (Forecast.solitary t) ?_ ?_
    · refine (Nat.cast_le.mpr card_image_le).trans (num.le.trans ?_)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    rintro g ⟨j,m,e,u⟩
    exact mem_image_of_mem _ (v j m e g u)

end QIso.Panel

