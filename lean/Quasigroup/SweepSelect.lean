import Quasigroup.SweepSquare

/-! Compare colors through the group of the supplied coset. Every call returns a list on the original group by a generator-wise inclusion and a translation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
namespace Motion
variable [Fintype X] (member : G → List G → Bool)
  (R : X → Y → Prop) (ok : ∀ g A, member g A = true ↔ g ∈ groupOf A) (q : Square R)

def test {s : State G} (F : Motion s X Y) : State G :=
  match s,F with
  | none,_ => none
  | some (r,L),D =>
    letI := D.action
    let m := fun (g : groupOf L) (A : List (groupOf L)) =>
      member g.val (A.map (groupOf L).subtype)
    Records.shift r (Sims.push (groupOf L).subtype (task R D.front m (internal L)).state)

include ok q in
theorem test_correct (F : Motion s X Y) (g : G) :
    Has (F.test member R) g ↔ ∃ h : Has s g, ∀ x, R x (F.act g h x) := by
  cases s with
  | none => exact ⟨False.elim,fun ⟨h,_⟩ => h⟩
  | some a =>
    obtain ⟨r,L⟩ := a
    letI := F.action
    let m := fun (g : groupOf L) (A : List (groupOf L)) =>
      member g.val (A.map (groupOf L).subtype)
    have t := task_correct R F.front m (internal L) q
      (Sims.member_subtype ok (groupOf L)) (internal_all L)
    rw [Has,test,Records.shift_eq,Sims.push_iff]
    constructor
    · rintro ⟨x,v,e⟩
      obtain rfl := show g = r*x.val by
        rw [show x.val = r⁻¹*g from e,mul_inv_cancel_left]
      exact ⟨move r x,fun y => by rw [← F.slope_act]; exact (t x).mpr v y⟩
    rintro ⟨h,u⟩
    obtain ⟨a,v,rfl⟩ := mem_coset.mp (show g ∈ coset r (groupOf L) from h)
    refine ⟨⟨a,v⟩,(t _).mp ?_,by simp⟩
    intro x
    change R x (F.front (F.slope ⟨a,v⟩ x))
    rw [F.slope_act]
    exact u x

end Motion

end QIso.Sweep

