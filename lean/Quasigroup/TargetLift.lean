import Quasigroup.TargetRead
import Quasigroup.TargetCost

/-! A projection from any presented group is handled with the base of the target alone. No faithful action of the source is required. -/
set_option autoImplicit false
namespace QIso.Sims.Target
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} {C : Type w} [Group C] [MulAction C X] [DecidableEq X] [Fintype X]
  {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

variable (π : G →* C) (U : List X) (base : Base (⊤ : Subgroup C) U)

def lift (member : G → List G → Bool) (S : List G) : Lifter G C :=
  letI := MulAction.compHom X π
  let A := prepare member U S
  ⟨A.kernel,fun c => follow A.rows (fun x => c • x)⟩

include ok base

theorem exact (S : List G) : Exact (lift π U member S) π S := by
  letI := MulAction.compHom X π
  constructor
  · ext g
    rw [lift]
    dsimp only
    rw [kernel ok,Subgroup.mem_inf,MonoidHom.mem_ker]
    apply and_congr_right
    intro _
    constructor
    · exact fun h => base (π g) (Subgroup.mem_top _) h
    intro h x _
    change π g • x = x
    rw [h,one_smul]
  intro c m
  obtain ⟨g,h,e⟩ := Subgroup.mem_map.mp m
  let a := (lift π U member S).back c
  have t := realize ok U S (fun x => c • x) h (fun y _ =>
    show π g • y = c • y from by rw [e])
  refine ⟨t.1,?_⟩
  apply inv_mul_eq_one.mp
  apply base _ (Subgroup.mem_top _)
  intro y hy
  rw [mul_smul,← show π a • y = c • y from t.2 y hy,inv_smul_smul]

omit base in
theorem kernel_size [Finite G] (S : List G) :
    2^(lift π U member S).kernel.length ≤ Nat.card (groupOf (lift π U member S).kernel) := by
  letI := MulAction.compHom X π
  exact last ok U _ (Short.short ok S)

end QIso.Sims.Target
