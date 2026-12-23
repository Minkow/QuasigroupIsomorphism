import Quasigroup.CornerMotion

/-! The common diagonal class is invariant under the local generators.
Degree one has no fixed quotient, so that class vanishes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {s : R}

def changeSet (B : Frame R I) (L : ℕ → AddSubgroup R) :=
  {z | ∃ x ∈ L 1, ∃ y ∈ L 1, ∃ s, Fix B s ∧ (∃ k, Still B s k) ∧ y*s = s*x ∧ z = y-x}

def Generated (B : Frame R I) (L : ℕ → AddSubgroup R) :=
  L 1 ≤ AddSubgroup.closure (changeSet B L)

namespace Mobile
variable (d : Mobile B L) (h : Graded B L)
include d h

theorem delta (m : s ∈ Submonoid.closure (elementary B L)) (mx : x ∈ L 1) :
    ∃ y ∈ L 1, y*s = s*x ∧ ∀ i, B.entry y i i - B.entry x i i ∈ block B L 1 := by
  induction m using Submonoid.closure_induction generalizing x with
  | mem s p =>
    obtain ⟨y,r,e⟩ := p.1 x mx
    refine ⟨y,r,e,fun i => ?_⟩
    rcases p.2.2 i with a|⟨j,u,v,a⟩
    · have eq : B.entry y i i = B.entry x i i := through e _ _ _ _ a.1 a.2
      rw [eq,sub_self]
      exact (block B L 1).zero_mem
    exact a.delta h d.off p.1 p.2.1 mx r e
  | one => exact ⟨x,mx,by simp,fun _ => by simp⟩
  | mul a b _ _ f g =>
    obtain ⟨y,p,t,u⟩ := g mx
    obtain ⟨z,q,v,w⟩ := f p
    refine ⟨z,q,by rw [←mul_assoc,v,mul_assoc,t,mul_assoc],fun i => ?_⟩
    simpa only [sub_add_sub_cancel] using (block B L 1).add_mem (w i) (u i)

theorem same (m : x ∈ L 1) (i j : I) :
    B.entry x i i - B.entry x j j ∈ block B L 1 := by
  obtain ⟨_,p,_,r⟩ := d.one i j
  obtain ⟨y,_,e,k⟩ := d.delta h p m
  have eq : B.entry y j j = B.entry x i i := through e _ _ _ _ r.1 r.2
  rw [←eq]
  exact k j

theorem drop (gen : Generated B L) (m : x ∈ L 1) :
    B.o*x*B.o = 0 ∧ ∀ i, B.entry x i i ∈ block B L 1 := by
  have k := gen m
  clear m
  induction k using AddSubgroup.closure_induction with
  | mem z r =>
    obtain ⟨a,ha,b,hb,s,t,⟨j,f⟩,e,rfl⟩ := r
    constructor
    · rw [mul_sub,sub_mul,through e _ _ _ _ t.1 t.2,sub_self]
    intro i
    have eq : B.entry b j j = B.entry a j j := through e _ _ _ _ f.1 f.2
    have p := d.same h hb i j
    rw [eq] at p
    rw [B.sub,←sub_add_sub_cancel _ (B.entry a j j)]
    exact (block B L 1).add_mem p (d.same h ha j i)
  | zero => simp [Frame.entry]
  | add a b _ _ p q =>
    constructor
    · simp [mul_add,add_mul,p.1,q.1]
    intro i
    simpa only [Frame.entry,mul_add,add_mul] using (block B L 1).add_mem (p.2 i) (q.2 i)
  | neg a _ p =>
    constructor
    · simp [p.1]
    intro i
    simpa only [Frame.entry,mul_neg,neg_mul] using (block B L 1).neg_mem (p.2 i)

theorem steps (z : Generated B L) : Steps B L :=
  ⟨h,fun _ m => (d.drop h z m).1,fun x m i j => by
    by_cases q : i = j
    · subst j; exact (d.drop h z m).2 i
    exact d.off x m i j q,d.row,d.col⟩

end Mobile

end QIso.Corners
