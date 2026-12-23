import Quasigroup.ForkMass

/-! A record remembers both blocks and two labelled points. Given
the original support, the omitted apex lies in a small flat. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X}
    {x y t : X} {h l m k r n : ℕ}

abbrev Trace (X : Type u) (h : ℕ) := Blocks X h × X × X

omit [DecidableEq X] in
theorem trace_count (bound : Fintype.card X ≤ m) :
    (univ : Finset (Trace X h)).card ≤ m^(2*h+1+1) := by
  rw [card_univ]
  unfold Trace Blocks
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  apply le_trans _ (Nat.pow_le_pow_left bound _)
  rw [two_mul,pow_succ,pow_succ,pow_add]
  simp only [mul_assoc,le_refl]

def trace_flat (p : Trace X h) : Finset X :=
  insert p.2.1 (insert p.2.2 (joined p.1).toFinset)

def apex_flat (x : X) (p : Trace X h) : Finset X :=
  insert p.2.1 (insert x (joined p.1).toFinset)

omit [Fintype X] in
theorem trace_small (p : Trace X h) : (trace_flat p).card ≤ 2*h+2 := by
  have := card_insert_le p.2.1 (insert p.2.2 (joined p.1).toFinset)
  have := card_insert_le p.2.2 (joined p.1).toFinset
  have := (joined p.1).toFinset_card_le.trans_eq (joined_length _)
  unfold trace_flat
  omega

omit [Fintype X] in
theorem apex_small (x : X) (p : Trace X h) : (apex_flat x p).card ≤ 2*h+2 :=
  trace_small (p.1,p.2.1,x)

namespace Scene
variable (D : R.Scene h r n) {c : R.Code h r} {w : X × Blocks X h} {p : Trace X h}

def Traces (D : R.Scene h r n) (c : R.Code h r) (x : X) (w : X × Blocks X h) (p : Trace X h) :=
  p.1 = w.2 ∧ R.Has (apex_flat x p) w.1 ∧ D.joint.Has ((trace_flat p).image D.point) c

theorem trace_exists (fit : 4*h+4 ≤ n)
    (inside : D.joint.Interior ∅ (D.point x) (D.point y) c)
    (valid : R.JointBlock x y D.l w) : ∃ p : Trace X h, D.Traces c x w p := by
  obtain ⟨u,v,F⟩ := valid
  have len := joined_length w.2
  have lower := D.many_marks (by simp) len.le (by rw [card_empty]; omega)
    F (by rw [image_empty]; exact inside)
  rw [union_empty] at lower
  have := D.positive
  obtain ⟨⟨i,j⟩,hit⟩ := card_pos.mp (show 0 < (D.marks (joined w.2).toFinset u v c).card by omega)
  have e := (F.left.inner i).swap.rotate.on
  rw [union_empty] at e
  exact ⟨(w.2,u i,v j),rfl,e,(mem_filter.mp hit).2⟩

end Scene

def SmallFlats (R : Rank X) (h k : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ 2*h+2 → tally (R.Has S) ≤ k

namespace Scene
variable {D : R.Scene h r n} {c : R.Code h r}

theorem trace_multiplicity (small : R.SmallFlats h k)
    {W : Finset (X × Blocks X h)} {f : X × Blocks X h → Trace X h}
    (valid : ∀ w ∈ W, D.Traces c x w (f w)) (p : Trace X h) :
    (W.filter fun w => f w = p).card ≤ k := by
  apply le_trans _ (small (apex_flat x p) (apex_small x p))
  have ok (w : X × Blocks X h) (hw : w ∈ W.filter fun w => f w = p) : D.Traces c x w p := by
    obtain ⟨inW,e⟩ := mem_filter.mp hw
    rw [← e]
    exact valid _ inW
  apply card_le_card_of_injOn Prod.fst
  · exact fun w hw => mem_filter.mpr ⟨mem_univ _,(ok w hw).2.1⟩
  intro v hv w hw e
  exact Prod.ext e ((ok v hv).1.symm.trans (ok w hw).1)

theorem trace_decode (fit : 4*h+4 ≤ n) {P : Finset (R.Code h r)}
    (live : ∀ z ∈ P, ¬ D.joint.Has ∅ z) (inj : Set.InjOn (D.joint.direction ∅) ↑P)
    {x : R.Code h r → X} {W : R.Code h r → Finset (X × Blocks X h)}
    {f : R.Code h r → X × Blocks X h → Trace X h}
    (valid : ∀ c ∈ P, ∀ w ∈ W c, D.Traces c (x c) w (f c w)) (p : Trace X h) :
    (P.filter fun c => p ∈ (W c).image (f c)).card ≤ (2*h+2)*(2*D.l+1)^(2*h+1) := by
  let Z := P.filter fun c => p ∈ (W c).image (f c)
  have sub : Z ⊆ P := filter_subset _ _
  apply D.flat_count fit (trace_small p) Z _ (fun z hz => live _ (sub hz))
    (inj.mono (coe_subset.mpr sub)) ((R.cap _).trans (trace_small p))
  intro c hc
  obtain ⟨inP,hit⟩ := mem_filter.mp hc
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hit
  exact (valid _ inP _ hw).2.2

end Scene
end QIso.Geometry.Rank
