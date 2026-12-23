import Quasigroup.ProjectiveAxioms

/-! In every short flat the original independent generators also
generate by lines. Undo the last generator by projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset Presents
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {P : Finset X} {y : X} {c : R.Code h r}

theorem remove_last (eq : c.P = insert y P)
    (free : ¬R.Has P y) (off : ¬ D.joint.Has {D.point y} c) :
    ∃ d, D.InFlat P d ∧ D.joint.Has {d,D.point y} c := by
  have sub : P ⊆ c.P := by rw [eq]; exact subset_insert _ _
  have hy : y ∈ c.P := by rw [eq]; exact mem_insert_self _ _
  let I : Finset (R.Code h r) := {c,D.point y}
  have g : Fits c.P c.U c := ⟨Subset.refl _,Subset.refl _⟩
  have k : Fits c.P c.U (D.point y) := ⟨singleton_subset_iff.mpr hy,empty_subset _⟩
  have G : Presents D c.P I c.U id :=
    ⟨c.fresh,by simpa [I] using And.intro g k,fun _ _ => Link.refl _ _ _⟩
  have out : ¬R.Has (insert y c.U.toFinset) c.pt :=
    mt (D.supply.panel_two c.fresh k g (by have := D.ranks; omega) (D.small_code c)).mpr off
  have away : ¬R.Has (P ∪ c.U.toFinset) y := by
    rw [union_comm]
    exact mt (c.fresh.persist (R.spans_of_subset sub) (R.member hy)).mp free
  have on : R.Has (P ∪ insert y c.U.toFinset) c.pt := by
    rw [union_insert,← insert_union,← eq]
    exact c.support
  obtain ⟨p,_,b,_⟩ := D.basic_bounds
  have bound : (c.P ∪ c.U.toFinset).card ≤ volume h r n := by have := c.full; omega
  obtain ⟨V,v,len,H,mem,link⟩ := D.project ((card_le_card sub).trans c.size)
    (by have := c.length; omega) bound (union_subset_union sub (Subset.refl _))
    (mem_union_left _ hy) away on out
  rw [union_comm] at H
  have cap : (V ++ c.U).length ≤ 10*slots h r := by
    rw [List.length_append]
    have := c.length
    omega
  rw [← List.toFinset_append] at mem link
  have size : I.card ≤ 8 := card_le_two.trans (by decide)
  obtain ⟨d,_,flat,read⟩ := (G.extend H).read_new c.size size cap sub mem (uninsert link.other)
  have left := read I (Subset.refl _)
  have right := read {D.point y} (singleton_subset_iff.mpr (by simp [I]))
  unfold I at left
  rw [image_insert,image_singleton,insert_union,singleton_union] at left
  rw [image_singleton,singleton_union] at right
  exact ⟨d,flat,(left.mpr link.xy).exchange (mt right.mp link.other)⟩

theorem through_last (small : (insert y P).card ≤ r)
    (free : ¬R.Has P y) (flat : D.InFlat (insert y P) c) :
    D.joint.Has {D.point y} c ∨ ∃ d, D.InFlat P d ∧ D.joint.Has {d,D.point y} c := by
  obtain ⟨a,support,link⟩ := (D.recode_iff small flat.1).mp flat.2
  by_cases e : D.joint.Has {D.point y} c
  · exact Or.inl e
  obtain ⟨d,mem,hit⟩ := D.remove_last support free (mt (link.point _).mpr e)
  exact Or.inr ⟨d,mem,(link.point _).mpr hit⟩

/-- A line-closed property holding at the original points holds on
their full matroid flat. The conditions include parallel replacements. -/
theorem line_induction (small : P.card ≤ r) (ind : R.r P = P.card)
    (f : R.Code h r → Prop) (start : ∀ x ∈ P, f (D.point x))
    (closed : ∀ a b, f a → f b → ∀ c, ¬ D.joint.Has ∅ c → D.joint.Has {a,b} c → f c)
    (mem : D.InFlat P c) : f c := by
  induction P using Finset.induction_on generalizing c with
  | empty =>
    have on := mem.2
    rw [image_empty] at on
    exact (mem.1 on).elim
  | @insert y P fresh ih =>
    rw [card_insert_of_notMem fresh] at ind small
    have fr : ¬ R.Has P y := by
      have := R.cap P
      unfold Has
      omega
    have basis : R.r P = P.card := by rw [gain fr] at ind; omega
    have fy := start y (mem_insert_self _ _)
    rcases D.through_last (by rwa [card_insert_of_notMem fresh]) fr mem with last|⟨d,hd,g⟩
    · exact closed _ _ fy fy c mem.1 (last.up (subset_insert _ _))
    · exact closed _ _ (ih (by omega) basis (fun x hx => start x (mem_insert_of_mem hx)) hd)
        fy c mem.1 g

end QIso.Geometry.Rank.Scene
