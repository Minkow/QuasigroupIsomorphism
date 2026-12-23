import Quasigroup.TraceRecord

/-! Incidence proof of (F12) for any transversal of the completed
points with at most two original support elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Prefix
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n m K A k : ℕ}
    (D : R.Scene h r n) {P : Finset (R.Code h r)} {c : R.Code h r}

include D in
theorem inhabited_ground : Nonempty X := by
  have t := D.room.trans_le (R.cap univ)
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ : Finset X).card by omega)
  exact ⟨x⟩

theorem interior_count (fit : 4*h+4 ≤ n) (pos : 0 < m) (order : Fintype.card X ≤ m)
    (dense : R.Abundant h D.l m A) (small : R.SmallFlats h k)
    (choices : ∀ x y, R.Apart ∅ x y → m ≤ K*tally (fun t => ¬ R.Has {x,y} t))
    (inside : ∀ c ∈ P, ∃ x y, D.joint.Interior ∅ (D.point x) (D.point y) c)
    (inj : Set.InjOn (D.joint.direction ∅) ↑P) :
    P.card ≤ m * (K*A^2*k*((2*h+2)*(2*D.l+1)^(2*h+1))) := by
  haveI := D.inhabited_ground
  choose! x y inner using inside
  let W (c : R.Code h r) := univ.filter (R.JointBlock (x c) (y c) D.l (h := h))
  have pair (c : R.Code h r) (hc : c ∈ P) : R.Apart ∅ (x c) (y c) := by
    apply (D.original_pair (by rw [card_empty]; omega)).mp
    rw [image_empty]
    exact (inner c hc).endpoints
  have encoder (c : R.Code h r) (hc : c ∈ P) (w : X × Blocks X h) (hw : w ∈ W c) :
      ∃ p : Trace X h, D.Traces c (x c) w p :=
    D.trace_exists fit (inner c hc) (mem_filter.mp hw).2
  choose! f good using encoder
  apply records P (univ : Finset (Trace X h)) W f (fun _ _ _ _ => mem_univ _) pos
    (a := 2*h+1) _ _ _ (trace_count order)
  · exact fun c hc => dense.forks (pair c hc) (choices _ _ (pair c hc))
  · exact fun c hc p _ => trace_multiplicity small (good c hc) p
  exact fun p _ => trace_decode fit (fun c hc => (inner c hc).third) inj good p

def Original (D : R.Scene h r n) (c : R.Code h r) :=
  ∃ x, D.joint.Link ∅ c (D.point x)

def OnPair (D : R.Scene h r n) (c : R.Code h r) :=
  ∃ S : Finset X, S.card ≤ 2 ∧ D.InFlat S c

theorem split_pair (onPair : D.OnPair c) (new : ¬D.Original c) :
    ∃ x y, D.joint.Interior ∅ (D.point x) (D.point y) c := by
  haveI := D.inhabited_ground
  obtain ⟨S,size,live,span⟩ := onPair
  have cold (x : X) : ¬D.joint.Has (insert (D.point x) ∅) c :=
    fun h => new ⟨x,(parallel_of_dep h live).toLink⟩
  have full : S.card = 2 := by
    by_contra bad
    obtain ⟨x,hx⟩ := card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
    have e := span.up (image_mono D.point hx)
    rw [image_singleton] at e
    exact cold x e
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp full
  rw [image_insert,image_singleton] at span
  exact ⟨x,y,span,cold x,cold y⟩

theorem originals (old : ∀ c ∈ P, D.Original c) (inj : Set.InjOn (D.joint.direction ∅) ↑P) :
    P.card ≤ Fintype.card X := by
  rw [← card_image_iff.mpr inj]
  apply le_trans _ (card_image_le (s := univ) (f := D.joint.direction ∅ ∘ D.point) |>.trans_eq card_univ)
  apply card_le_card
  intro z hz
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨x,hx⟩ := old c hc
  exact mem_image.mpr ⟨x,mem_univ _,(direction_iff.mpr hx).symm⟩

theorem pair_count (fit : 4*h+4 ≤ n) (pos : 0 < m) (order : Fintype.card X ≤ m)
    (dense : R.Abundant h D.l m A) (small : R.SmallFlats h k)
    (choices : ∀ x y, R.Apart ∅ x y → m ≤ K*tally (fun t => ¬ R.Has {x,y} t))
    (onPair : ∀ c ∈ P, D.OnPair c) (inj : Set.InjOn (D.joint.direction ∅) ↑P) :
    P.card ≤ m * (1+K*A^2*k*((2*h+2)*(2*D.l+1)^(2*h+1))) := by
  let B := P.filter D.Original
  let Z := P \ B
  have bp : B ⊆ P := filter_subset _ _
  have zp : Z ⊆ P := sdiff_subset
  have one := (D.originals (P := B) (fun _ h => (mem_filter.mp h).2)
    (inj.mono (coe_subset.mpr bp))).trans order
  have two := D.interior_count fit pos order dense small choices (P := Z) (by
    intro c hc
    apply D.split_pair (onPair c (zp hc))
    exact fun e => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨zp hc,e⟩))
    (inj.mono (coe_subset.mpr zp))
  rw [mul_add,mul_one]
  have eq : Z.card = P.card-B.card := card_sdiff_of_subset bp
  omega

end QIso.Geometry.Rank.Scene
