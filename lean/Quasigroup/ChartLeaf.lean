import Quasigroup.ChartRelations

/-! A new vertex supplies a rank unit even in the presence of many
edge expressions supported away from it. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.Atlas
open Term Finset
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A] (P : Atlas A)
    {S : Finset A} {D : Finset (Term A)} {a b v w c : A}

theorem zero_free (a : A) : P.points.Has (insert 0 S) a ↔ P.points.Has S a := by
  unfold Rank.Has
  rw [P.zero_has S,insert_comm a 0,P.zero_has]

theorem away (h : ¬ P.points.Has S a) (d : ∀ t ∈ D, Uses S t) :
    P.R.r (D ∪ S.image atom) < P.R.r (insert (atom a) (D ∪ S.image atom)) := by
  apply lt_of_le_of_ne (P.R.mono (subset_insert _ _))
  intro e
  apply P.R.fresh_of_span (fun x hx => P.local_span (d x hx)) _ e.symm
  intro he
  apply h
  change P.R.r (image atom (insert a S)) = _
  rw [image_insert]
  exact he

theorem leaf (h : ¬ P.points.Has S a) (bt : b ∈ S) (vt : v ∈ S)
    (d : ∀ t ∈ D, Uses S t) :
    ∃ t E, D ⊆ E ∧ P.R.r E < P.R.r (insert t E) ∧
      P.R.r (insert t (insert (edge a b v) E)) = P.R.r (insert (edge a b v) E) := by
  refine ⟨atom a,_,subset_union_left,P.away h d,?_⟩
  apply (P.recover a b v).1.up
  exact insert_subset (mem_insert_self _ _) (insert_subset
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ bt)))
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ vt)))))

theorem gain (h : ¬ P.points.Has S a) (bt : b ∈ S) (vt : v ∈ S)
    (d : ∀ t ∈ D, Uses S t) :
    P.R.r (insert (edge a b v) D) = P.R.r D + 1 := by
  obtain ⟨t,E,inc,up,recover⟩ := P.leaf h bt vt d
  exact P.R.fresh_edge inc up recover

theorem splice (h : ¬ P.points.Has S b) (ha : a ∈ S) (hc : c ∈ S)
    (hv : v ∈ S) (hw : w ∈ S) (d : ∀ t ∈ D, Uses S t) :
    P.R.r (insert (edge a b v) (insert (edge b c w) D)) =
      P.R.r (insert (pair a c v w) D) + 1 := by
  have e : ∀ t ∈ insert (pair a c v w) D, Uses S t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|tD
    · exact ⟨ha,hc,hv,hw⟩
    · exact d t tD
  obtain ⟨u,z⟩ := P.combine a b c v w
  apply P.R.splice _ _ _ _ _ _ subset_union_left (P.away h e) _ u z
  apply (P.recover a b v).2.up
  exact insert_subset (mem_insert_self _ _) (insert_subset
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ ha)))
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hv)))))

theorem zero_chord (h : ¬ P.points.Has {b} a) :
    P.R.r {edge a b 0} = 1 := by
  have h' := P.gain (S := insert 0 {b}) (D := ∅) (mt (P.zero_free _).mp h)
    (by simp : b ∈ insert 0 ({b} : Finset A)) (mem_insert_self 0 _) (by simp)
  simpa using h'

end QIso.Geometry.Atlas
