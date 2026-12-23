import Quasigroup.NameSeedCombined

/-! No test for a nonempty plan occurs in this decision. The only preliminary tests are literal size, the stored coset and a scalar test on the target vectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
variable {W : Type u} [AddCommGroup W] [Finite W] {v : Axis.{u}}
    {A : Profile P v.V} {B : Profile Q W} {D : Gate A.Root B.Root} {m : ℕ}
    (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (vol : Entropy.Window.logOrder v.V ≤ 2*Real.logb 2 n)
    (left : Fintype.card α ≤ n) (right : Fintype.card β ≤ n)

def model (vol : Entropy.Window.logOrder v.V ≤ 2*Real.logb 2 n) : NameBoard.Model (AddAut v.V) [v] n where
  map := MonoidHom.inr (space []).T (AddAut v.V)
  faithful := fun _ _ t => congrArg Prod.snd t
  room := by simpa only [Carry.volume,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero] using vol

structure Report (A : Profile P v.V) (B : Profile Q W) (D : Gate A.Root B.Root)
    (m n c : ℕ) (ε : ℝ) where
  data : Decision A B D m n
  cost : ℕ
  paid : (cost:ℝ) ≤ ((n:ℝ)+2) * NameBoard.budget n c ε

def failure (bad : ¬ Nonempty (Plan A B D)) : Report A B D m n c ε :=
  ⟨.no bad,0,by rw [Nat.cast_zero]; unfold NameBoard.budget; positivity⟩

variable {G : Type u} [Group G]
def inspect (left : Fintype.card α ≤ n) (right : Fintype.card β ≤ n)
    (vol : Entropy.Window.logOrder v.V ≤ 2*Real.logb 2 n)
    (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c) (old : Root G D m) : Report A B D m n c ε := by
  letI := Fintype.ofFinite v.V
  letI := Fintype.ofFinite W
  by_cases eq : Fintype.card α = Fintype.card β
  · cases old with
    | no h => exact failure (fun ⟨p⟩ => h _ p.old)
    | yes s len =>
      by_cases test : valid v W = true
      · let t := identify v W ((valid_iff v W).mp test)
        have p : Nat.card v.V ≤ 2^(2*costLog n) := by
          apply KnownBoard.of_log Nat.card_pos
          rw [Nat.cast_mul,Nat.cast_ofNat]
          exact vol.trans (mul_le_mul_of_nonneg_left (KnownBoard.log_upper w.core.big) (by norm_num))
        let C : Bounds A B n := ⟨w.core.big,left,right,p⟩
        let a := model (v := v) vol
        let r := solve A B t a w law C (AxisLift.keys v) (AxisLift.whole v) eq
        exact ⟨read s len r.data,r.spent,
          price A B t a w law C (AxisLift.keys v) (AxisLift.whole v) eq⟩
      exact failure (fun ⟨p⟩ => test ((valid_iff v W).mpr (necessary v W p.g)))
  exact failure (fun ⟨p⟩ => eq (Fintype.card_congr p.origin))

end QIso.NameSeed

