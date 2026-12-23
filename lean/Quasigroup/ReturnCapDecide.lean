import Quasigroup.ReturnCapRecover

/-! Test an affine equation modulo translations by a single exact search in the original translation subgroup. The group of translations need not act faithfully. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

variable {N : Subgroup G} {A : Type t} [AddCommGroup A] {P : Action G I A R}
    {K : Type l} {D : K → Type*} [∀ k, AddCommGroup (D k)] {φ : ∀ k, R →+ D k}
    (d : P.Layer N) (seen : Reads X (fun g : N => P.offset g.val))

variable [DecidableEq R] (bound : Nat.card X ≤ b) {L : List I} (all : ∀ i, i ∈ L)
    {T : List N} (gen : groupOf T = ⊤) {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

theorem exists_iff {s : State G} {F : G → Prop} (e : (reply s).Correct F) :
    s.isSome = true ↔ ∃ g, F g := by
  cases s with
  | none => exact ⟨by simp,fun t => (Reply.rejected.mp e t).elim⟩
  | some a => exact ⟨fun _ => ⟨a.1,Reply.contains e⟩,fun _ => rfl⟩

def accepts (P : Action G I A R) (N : Subgroup G) (T : List N) (L : List I) (b : ℕ)
    (member : G → List G → Bool) (a c : I → R) (g : G) : Bool :=
  (Equations.compute (fun k : N => P.offset k.val) (AddMonoidHom.id _) L b
    (fun k Y => member k.val (Y.map N.subtype)) T (c - P.move g a)).isSome

include d seen bound all gen ok in
theorem accepts_iff (a c : I → R) (g : G) :
    accepts P N T L b member a c g = true ↔ P.Equation a c g := by
  have ad (y z : N) : P.offset (y*z).val = P.offset y.val + P.offset z.val := by
    funext i
    rw [Subgroup.coe_mul,P.compose,d.fix _ z.property,Equiv.Perm.one_apply,add_comm]
    rfl
  have v := compute ad seen bound L all (Sims.member_subtype ok N) gen (c - P.move g a)
  refine (exists_iff v).trans ?_
  rw [Action.Equation,P.restore]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,e⟩ := d.offset k.val k.property
    exact ⟨t,by rw [←e,h,add_sub_cancel]⟩
  rintro ⟨t,h⟩
  obtain ⟨k,m,e⟩ := d.lift t
  exact ⟨⟨k,m⟩,e.trans (by rw [←h,add_sub_cancel_left])⟩

end QIso.ReturnCap

