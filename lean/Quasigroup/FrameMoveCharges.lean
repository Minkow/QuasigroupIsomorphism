import Quasigroup.FrameMoveSolve

/-! The bound counts every listed system for every target, including duplicates, empty systems, failed candidates and rigid conflicts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette
variable {m n d T : ℕ} (e₀ : Move s t) (L : Constraints s t)
open Numbering.Paper Restriction Forecast
variable {J : Type w} (H : Finset J) (U : J → Suite s t)

def total (w : Constraints s t → ℕ) := ∑ j ∈ H, ((U j).map w).sum

theorem sum_at (A : Suite s t) (w : Constraints s t → ℕ) (a b : ℕ)
    (h : ∀ l, w l ≤ a*(l.length+b)) :
    (A.map w).sum ≤ a*(A.flatten.length+A.length*b) := by
  induction A with
  | nil => simp
  | cons l A ih =>
    rw [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,List.length_cons,
      Nat.succ_mul,show l.length+A.flatten.length+(A.length*b+b) =
        l.length+b+(A.flatten.length+A.length*b) from by omega,Nat.mul_add a (l.length+b)]
    exact Nat.add_le_add (h l) ih

theorem total_le (w : Constraints s t → ℕ) (a b : ℕ) (h : ∀ l, w l ≤ a*(l.length+b)) :
    total H U w ≤ a*((∑ j ∈ H, (U j).flatten.length)+(∑ j ∈ H, (U j).length)*b) := by
  refine (sum_le_sum fun j _ => sum_at (U j) w a b h).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul]

variable {H U} {F : Cell s → Z} {g : J → Cell t → Z}
    (v : Valid H g F T d U)

include v

theorem total_forms (sq : Squarefree n) (base : n ≤ 2^T) (len : s.length ≤ T) :
    total H U (fun l => fields e₀ l n) ≤ T*(2^(prefixBits T+footprint d)+2^prefixBits T*(T+1)) := by
  apply (total_le H U _ T (T+1) ?_).trans
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add (Flatten.total H g v) (Nat.mul_le_mul_right _ v.2))
  intro l
  rw [field_count,add_assoc]
  exact Nat.mul_le_mul (Primary.keys sq base) (Nat.add_le_add_left (Nat.add_le_add_right len _) _)

theorem total_queries :
    total H U (fun l => (queries e₀ l).length) ≤ 2^(prefixBits T+footprint d) := by
  refine (total_le H U _ 1 0 (fun l => by simpa using (orbit_count e₀ l).1)).trans ?_
  simpa using Flatten.total H g v

end QIso.Plot.Move

