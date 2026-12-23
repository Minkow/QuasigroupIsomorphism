import Quasigroup.GraphMarks

/-! Restrict the action to the source stabilizer and its free rows.
The representative pulls the target back to these very same rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)

variable (b c : Pattern I R Z) (u : G)

def target (i : b.Open) := (P.pull c u).time i.val

def mapOf (i : b.Open) := P.L i.val

theorem target_ok (h : P.Honors b c u) :
    P.target b c u - b.times ∈ compatible (P.mapOf b) := by
  have e : P.target b c u = (fun x : b.Open => c.time (P.perm u x.val)) -
      (fun x : b.Open => P.offset u x.val) :=
    funext fun i => P.pull_time c u _
  intro v rel
  rw [e,delta_sub,delta_sub,←h.equation v rel,add_sub_cancel_right,sub_self]

variable (J : Subgroup G) (stable : ∀ g ∈ J, P.Labels b b g)

def livePerm : J →* Equiv.Perm b.Open where
  toFun g := {
    toFun := liveMap (stable g g.property)
    invFun := liveMap (stable g g.property).back
    left_inv := fun i => Subtype.ext (show P.perm g.val⁻¹ (P.perm g.val i.val) = i.val by
      simp only [←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply])
    right_inv := fun i => Subtype.ext (show P.perm g.val (P.perm g.val⁻¹ i.val) = i.val by
      simp only [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]) }
  map_one' := Equiv.ext fun i => Subtype.ext (show P.perm 1 i.val = i.val by rw [map_one]; rfl)
  map_mul' g h := Equiv.ext fun i => Subtype.ext
    (show P.perm (g.val*h.val) i.val = P.perm g.val (P.perm h.val i.val) by rw [map_mul]; rfl)

def restrict : Action J b.Open A R where
  perm := P.livePerm b J stable
  offset g i := P.offset g.val i.val
  compose g h i := P.compose g.val h.val i.val
  L := P.mapOf b
  transport g := by
    obtain ⟨T,h⟩ := P.transport g.val
    exact ⟨T,fun i => h i.val⟩

theorem actual (hu : P.Labels b c u) (g : J) :
    P.Exact b c (u*g.val) ↔ (P.restrict b J stable).move g b.times = P.target b c u := by
  rw [exact_if hu (stable _ g.property),eq_comm,funext_iff]
  rfl

theorem error_ok (g : J) (h : P.Honors b b g.val) :
    (P.restrict b J stable).error b.times g ∈ compatible (P.mapOf b) := by
  let Q := P.restrict b J stable
  have k : Q.Graphs b.times b.times g := by
    intro v rel y
    have v' := h.equation v rel
    change y = delta b.times v ↔ y + _ = delta (fun x : b.Open => b.time (P.perm g.val x.val)) v
    rw [←v']
    exact (add_left_inj _).symm
  exact (Q.graphs_iff _ _ _).mp k

theorem restrict_translation {g : J} {a : A} (fix : P.perm g.val = 1)
    (t : P.offset g.val = imageRows P.L a) :
    let Q := P.restrict b J stable
    Q.perm g = 1 ∧ Q.offset g = imageRows Q.L a := by
  refine ⟨Equiv.ext fun i => Subtype.ext ?_,funext fun i => congrFun t i.val⟩
  change P.perm g.val i.val = i.val
  rw [fix]
  rfl

end Action
end QIso.Shifts
