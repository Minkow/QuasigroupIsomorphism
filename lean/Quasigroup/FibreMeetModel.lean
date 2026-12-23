import Quasigroup.FibreMeetWindow

/-! The original probes suffice for the two independent coordinates. The model doubles the axis list once, independently of the number of intersections performed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}
open FibreScale KnownBoard Clifford PrimeCuts
variable {k : ℕ} (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
open FibreAction
variable {O : Type u} [Group O] [Finite O] [Finite G]
    (p : WideBoard.Model O l n c ε) (π : G →* O) (q : Paid π n k)

def model : WideBoard.Model (G × G) (l++l) (enlarge n ε) c (tune ε) where
  cover := square (p.cover.pull π)
  size := (square_order _).trans ((mul_le_mul_of_nonneg_left
    ((pull_size p.cover π).trans (add_le_add q.size p.size)) (by norm_num)).trans (order w top))
  mass := (square_mass _).trans ((mul_le_mul_of_nonneg_left
    ((pull_mass p.cover π).trans (add_le_add q.mass p.mass)) (by norm_num)).trans (mass w top))
  probe g := tests (p.probe (π g.1)) (p.probe (π g.2))
  test g t := by
    rw [tests_iff,←p.test,←p.test]
    rfl
  room := by
    have v : Carry.volume (l ++ l) = Carry.volume l + Carry.volume l := by
      simp only [Carry.volume,List.map_append,List.sum_append]
    rw [v]
    linarith [p.room,raised w top]

def twice (A : Board G) : Board (G × G) :=
  A.join (A.pull (MonoidHom.snd G G)) (MonoidHom.fst G G)

omit [Finite G] in
theorem based (A : Board G) (a : A.Based) : (twice A).Based := by
  intro g e
  obtain ⟨h,t⟩ := (A.fixes _ _ g).mp e
  exact Prod.ext (a g.1 h) (a g.2 t)

omit [Finite G] in
theorem degree (A : Board G) : (twice A).degree = A.degree + A.degree :=
  A.degree_join _ _

end QIso.FibreMeet

