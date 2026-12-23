import Quasigroup.LetterArithmetic
import Quasigroup.SmallCharts

/-! Each expression represents either the zero vector or a single ray.
The corresponding rank is obtained by allowing empty supports in a
pullback. The span criterion uses the additive subgroup underlying a
linear span. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso
open Finset
universe u v

namespace Geometry
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]

def Rank.collect (R : Rank X) (f : Y → Finset X) (bound : ∀ t, (f t).card ≤ 1) : Rank Y where
  r S := R.r (S.biUnion f)
  mono _ _ sub := R.mono (biUnion_subset_biUnion_of_subset_left f sub)
  cap S := (R.cap _).trans (by simpa using card_biUnion_le_card_mul S f 1 (fun t _ => bound t))
  submod S T := by
    have join : (S ∪ T).biUnion f ⊆ S.biUnion f ∪ T.biUnion f := by
      intro z hz
      obtain ⟨x,h,e⟩ := mem_biUnion.mp hz
      rcases mem_union.mp h with a | b
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,a,e⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,b,e⟩)
    have meet : (S ∩ T).biUnion f ⊆ S.biUnion f ∩ T.biUnion f :=
      subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
        (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
    exact (Nat.add_le_add (R.mono join) (R.mono meet)).trans (R.submod _ _)

namespace Term

def args : Term Y → Finset Y
  | atom a => {a}
  | edge a b c => {a,b,c}
  | pair a b c d | four a b c d => {a,b,c,d}

theorem small (t : Term Y) : (args t).card ≤ 6 := by
  have h (a b c d : Y) : ({a,b,c,d} : Finset Y).card ≤ 6 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_three.trans (by decide)))
  cases t with
  | atom => simp [args]
  | edge => exact card_le_three.trans (by decide)
  | pair | four => exact h _ _ _ _

theorem self (t : Term Y) : Uses (args t) t := by cases t <;> simp [args,Uses]

end Term
end Geometry

namespace Projective
open Geometry Geometry.Rank Geometry.Term
variable {X : Type u} [DecidableEq X] {B : Frame X} {F : Patch B} {S : Finset X}
    {l : B.Label} {x : F.V}

theorem Patch.Placed.in_span (h : F.Placed l x) (e : B.In S l) :
    x ∈ coord F.K F.f S := by
  rcases l with _|⟨d,m⟩
  · rw [show x = 0 from h]; exact Submodule.zero_mem _
  obtain ⟨k,rfl⟩ := h.1.along
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d,e,rfl⟩)

theorem Patch.Placed.dependent (h : F.Placed l x) (hs : S ⊆ F.area)
    (e : x ∈ coord F.K F.f S) : B.N.r (B.support l ∪ S) = B.N.r S := by
  rcases l with _|⟨d,m⟩
  · simp [Frame.support]
  rw [Frame.support,singleton_union]
  apply (F.span S hs d h.1.mem).mpr
  obtain ⟨k,hk,g⟩ := h.1.factor
  rw [← (coord F.K F.f S).smul_mem_iff hk,g]
  exact e

namespace World
variable {W : World B} {A : Finset W.Letter} {t : Term W.Letter}

def contains (F : Patch B) (A : Finset W.Letter) :=
  ∀ a ∈ A, B.In F.area a.val

theorem common_patch (A : Finset W.Letter) (small : A.card ≤ 6) :
    ∃ F : Patch B, contains F A := by
  let g : W.Letter → Finset X := fun a => B.support a.val
  have h : A.biUnion g ⊆ W.O :=
    biUnion_subset_iff_forall_subset.mpr fun a _ => (B.supported _ _).mpr a.inside
  have e : (A.biUnion g).card ≤ A.card := by
    simpa using card_biUnion_le_card_mul A g 1 (fun a _ => B.small a.val)
  obtain ⟨F,sub⟩ := W.patches _ h (e.trans small)
  exact ⟨F,fun a ha => (B.supported _ _).mp (biUnion_subset_iff_forall_subset.mp sub a ha)⟩

theorem contains.uses (h : contains F A) (ht : Uses A t) : contains F t.args := by
  intro x hx
  apply h
  cases t <;> simp only [Uses] at ht <;> simp only [args,mem_insert,mem_singleton] at hx
  · exact hx.symm ▸ ht
  · rcases hx with rfl|rfl|rfl <;> tauto
  all_goals rcases hx with rfl|rfl|rfl|rfl <;> tauto

theorem agree {G : Patch B} (t : Term W.Letter) (a : contains F t.args) (b : contains G t.args) :
    F.Lift G (value (read F) t) (value (read G) t) := by
  have h (v : W.Letter) (hv : v ∈ t.args) : F.Lift G (read F v) (read G v) :=
    Patch.Lift.of_eval (a v hv) (b v hv)
  cases t with
  | atom x => exact h x (by simp [args])
  | edge x y z =>
    exact ((h y (by simp [args])).sub (h x (by simp [args]))).add
      (h z (by simp [args]))
  | pair x y z w =>
    exact ((h y (by simp [args])).sub (h x (by simp [args]))).add
      ((h z (by simp [args])).add (h w (by simp [args])))
  | four x y z w =>
    exact ((h x (by simp [args])).add (h y (by simp [args]))).add
      ((h z (by simp [args])).add (h w (by simp [args])))

def label (t : Term W.Letter) : B.Label :=
  let F := (common_patch t.args t.small).choose
  F.encode (value (read F) t)

theorem label_placed (h : contains F A) (ht : Uses A t) :
    F.Placed (label t) (value (read F) t) :=
  (agree t (common_patch t.args t.small).choose_spec (h.uses ht)).place_right
    (Patch.encode_placed _ _)

theorem atom_label (a : W.Letter) : label (atom a) = a.val := by
  obtain ⟨F,h⟩ := common_patch (atom a).args (atom a).small
  exact (label_placed h (atom a).self).same_label (F.eval_placed (h a (by simp [args])))

def rank (W : World B) : Rank (Term W.Letter) :=
  B.N.collect (fun t => B.support (label t)) (fun _ => B.small _)

theorem rank_one (t : Term W.Letter) :
    W.rank.r {t} = B.N.r (B.support (label t)) := by
  simp only [rank,Rank.collect,singleton_biUnion]

theorem rank_zero (t : Term W.Letter) : W.rank.r {t} = 0 ↔ label t = none := by
  rw [rank_one,B.null]

end World
end Projective
end QIso
