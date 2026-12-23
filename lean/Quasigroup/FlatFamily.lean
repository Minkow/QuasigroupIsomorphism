import Quasigroup.Recode

/-! Realize several prescribed points in a single flat, with a separate
short code for each one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {P : Finset X} {I J : Finset (R.Code h r)} {W : List X}
    {f : R.Code h r → R.Code h r}

structure Presents (D : R.Scene h r n) (P : Finset X) (I : Finset (R.Code h r))
    (W : List X) (f : R.Code h r → R.Code h r) : Prop where
  free : R.Adds P W
  fits : ∀ c ∈ I, Fits P W (f c)
  linked : ∀ c ∈ I, D.joint.Link ∅ c (f c)

namespace Scene
variable (D : R.Scene h r n)

theorem together (small : P.card ≤ r) (few : I.card ≤ 8) (on : ∀ c ∈ I, D.InFlat P c) :
    ∃ (W : List X) (f : R.Code h r → R.Code h r), W.length ≤ I.card*slots h r ∧
      Presents D P I W f := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨[],id,Nat.zero_le _,adds_nil _ _,by simp,by simp⟩
  | @insert c I out ih =>
    rw [card_insert_of_notMem out] at few ⊢
    obtain ⟨W,f,len,G⟩ := ih (by omega) (fun d hd => on d (mem_insert_of_mem hd))
    have cap : (W.toFinset ∪ P).card ≤ volume h r n := by
      obtain ⟨a,_,b,_⟩ := D.basic_bounds
      have := Nat.mul_le_mul_right (slots h r) (show I.card ≤ 7 by omega)
      have := card_union_le W.toFinset P
      have := W.toFinset_card_le
      omega
    obtain ⟨b,eq,new,link⟩ := D.recode small cap (on c (mem_insert_self _ _))
    refine ⟨b.U ++ W,Function.update f c b,?_,G.free.merge new,?_,?_⟩
    · rw [List.length_append,add_mul,one_mul]
      have := b.length
      omega
    · intro d hd
      rcases mem_insert.mp hd with rfl|di
      · rw [Function.update_self]
        exact ⟨by rw [eq],by rw [List.toFinset_append]; exact subset_union_left⟩
      rw [Function.update_of_ne (show d ≠ c from fun e => out (e ▸ di))]
      exact (G.fits d di).enlarge (Subset.refl _) (by
        rw [List.toFinset_append]; exact subset_union_right)
    · intro d hd
      rcases mem_insert.mp hd with rfl|di
      · rwa [Function.update_self]
      rw [Function.update_of_ne (show d ≠ c from fun e => out (e ▸ di))]
      exact G.linked d di

end Scene

namespace Presents
variable {D : R.Scene h r n} (G : Presents D P I W f)
include G

theorem panel (sub : J ⊆ I) : Panel P W (J.image f) := by
  refine ⟨G.free,?_⟩
  intro d hd
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
  exact G.fits c (sub hc)

theorem links (sub : J ⊆ I) (S : Finset (R.Code h r)) :
    D.joint.r (J ∪ S) = D.joint.r (J.image f ∪ S) := by
  have e := Link.images (R := D.joint) (S := S) (I := J) (f := id) (g := f)
    (fun c hc => (G.linked c (sub hc)).up (empty_subset _))
  rw [image_id] at e
  rw [← cut_rank,← cut_rank,e]

theorem read (sub : J ⊆ I) (fit : J.card ≤ n) (len : W.length ≤ volume h r n) :
    D.joint.r J = (R.cut W.toFinset).r (J.image (Code.pt ∘ f)) := by
  have h := G.links sub ∅
  rw [union_empty,union_empty] at h
  rw [h,D.supply.panel_rank (G.panel sub) (card_image_le.trans fit) len,image_image]

theorem represented (c : R.Code h r) (hc : c ∈ I) :
    (R.cut W.toFinset).Has P (f c).pt := by
  rw [cut_has]
  exact (G.fits c hc).under

end Presents
end QIso.Geometry.Rank
