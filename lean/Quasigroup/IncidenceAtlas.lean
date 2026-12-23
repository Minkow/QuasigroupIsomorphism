import Quasigroup.TermRank
import Quasigroup.ChartAlphabet

/-! Discharge all the chart conditions, including span, on an
alphabet obtained solely from the finite incidence structure. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.World
open Geometry Geometry.Rank Geometry.Term Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {W : World B} {F : Patch B}
    {A : Finset W.Letter} {t : Term W.Letter} {D : Finset (Term W.Letter)}

theorem contains.span (h : contains F A) (ht : Uses A t) (hd : ∀ x ∈ D, Uses A x)
    (dep : ∀ M : AddSubgroup F.V, (∀ x ∈ D, value (read F) x ∈ M) → value (read F) t ∈ M) :
    W.rank.Has D t := by
  let g : Term W.Letter → Finset X := fun x => B.support (label x)
  let S := D.biUnion g
  have sub : S ⊆ F.area := biUnion_subset_iff_forall_subset.mpr
    fun x hx => (B.supported _ _).mpr (label_placed h (hd x hx)).inside
  have base : value (read F) t ∈ coord F.K F.f S := by
    apply dep (coord F.K F.f S).toAddSubgroup
    intro x hx
    exact (label_placed h (hd x hx)).in_span ((B.supported _ _).mp
      (fun _ hz => mem_biUnion.mpr ⟨x,hx,hz⟩))
  change B.N.r ((insert t D).biUnion g) = B.N.r S
  rw [biUnion_insert]
  exact (label_placed h ht).dependent sub base

def chart (h : contains F A) : Chart W.rank plus A where
  V := F.V
  f := read F
  inj _ ha _ hb e := read_inj (h _ ha) (h _ hb) e
  zero := read_zero F W
  neg _ ha _ := Letter.read_neg (h _ ha)
  sum _ ha _ hb _ hc := read_plus (h _ ha) (h _ hb) (h _ hc)
  null t ht := (rank_zero t).trans (label_placed h ht).zero_iff.symm
  span _ _ ht hd := h.span ht hd

def atlas (W : World B) : Atlas W.Letter where
  R := W.rank
  plus := plus
  charts A e := ⟨chart (common_patch A e).choose_spec⟩

variable [Fintype X]

theorem input_rank (W : World B) :
    W.atlas.points.r univ = B.N.r W.O := by
  let g : Term W.Letter → Finset X := fun x => B.support (label x)
  have e : (univ.image atom).biUnion g = W.O := by
    apply Subset.antisymm
    · apply biUnion_subset_iff_forall_subset.mpr
      intro t ht
      obtain ⟨a,_,rfl⟩ := mem_image.mp ht
      unfold g
      rw [atom_label]
      exact (B.supported _ _).mpr a.inside
    intro d hd
    obtain ⟨F,h⟩ := W.covers d hd
    obtain ⟨m,_⟩ := (F.encode_placed _).direction (F.given h)
    let a : W.Letter := ⟨some ⟨d,m⟩,hd⟩
    apply mem_biUnion.mpr
    refine ⟨atom a,mem_image_of_mem _ (mem_univ _),?_⟩
    unfold g
    rw [atom_label]
    exact mem_singleton_self _
  exact congrArg B.N.r e

theorem room (W : World B) {s : ℕ} (le : 400*s + 10 ≤ B.N.r W.O) :
    W.atlas.Room s :=
  ⟨univ,le.trans_eq W.input_rank.symm⟩

def axes (W : World B) {p : ℕ} (hp : p.Prime) (dvd : p ∣ B.q) : Atlas.Axes W.atlas p where
  mul a := Letter.times a.val
  one v := by
    letI : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [ZMod.val_one,Letter.times_one]
  zero v := by rw [ZMod.val_zero,Letter.times_zero]
  add := Letter.times_add hp dvd

end QIso.Projective.World
