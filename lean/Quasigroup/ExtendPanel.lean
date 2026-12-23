import Quasigroup.FlatFamily

/-! Insert a newly observed point into a small realization. The new code
works for every subset of the old points at the same time. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S T : Finset X} {x y : X}

theorem Link.rank_insert (h : R.Link S x y) (T : Finset X) :
    (R.cut S).r (insert x T) = (R.cut S).r (insert y T) := by
  have e : (R.cut S).Link ∅ x y := by simpa
  simpa using e.yx.alternate e.xy T

namespace Presents
variable [Fintype X] {h r n : ℕ} {D : R.Scene h r n} {P Q : Finset X}
    {I J : Finset (R.Code h r)} {V W : List X} {f : R.Code h r → R.Code h r}
    (G : Presents D P I W f)

include G

theorem extend (fresh : R.Adds (W.toFinset ∪ P) V) : Presents D P I (V ++ W) f :=
  ⟨G.free.merge fresh,fun c hc => (G.fits c hc).enlarge (Subset.refl _)
    (by rw [List.toFinset_append]; exact subset_union_right),G.linked⟩

theorem side (sub : J ⊆ I) :
    R.Spans (W.toFinset ∪ P) (J.image (Code.pt ∘ f)) := by
  intro t ht
  obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
  rw [union_comm]
  exact (G.fits c (sub hc)).under

theorem add_point (small : P.card ≤ r) (few : I.card ≤ 8)
    (cap : W.length ≤ 10*slots h r)
    (qp : Q ⊆ P) (on : R.Has (Q ∪ W.toFinset) x) (out : ¬R.Has W.toFinset x) :
    ∃ d : R.Code h r, d.P = Q ∧
      ∀ J ⊆ I, D.joint.r (insert d J) =
        (R.cut W.toFinset).r (insert x (J.image (Code.pt ∘ f))) := by
  obtain ⟨a,_,b,k⟩ := D.basic_bounds
  have low : (P ∪ W.toFinset).card ≤ inputSize h r n := by
    have := W.toFinset_card_le
    have := card_union_le P W.toFinset
    omega
  obtain ⟨d,dp,fresh,link⟩ := D.encode ((card_le_card qp).trans small)
    (union_subset_union qp (Subset.refl _)) cap low (G.free.weaken qp) on out
  rw [union_comm] at fresh link
  have H := G.extend fresh
  have gd : Fits P (d.U ++ W) d :=
    ⟨by rwa [dp],by rw [List.toFinset_append]; exact subset_union_left⟩
  refine ⟨d,dp,?_⟩
  intro J sub
  have size : (insert d (J.image f)).card ≤ n := by
    have := card_insert_le d (J.image f)
    have := card_image_le (s := J) (f := f)
    have := card_le_card sub
    have := D.ranks
    omega
  have len : (d.U ++ W).length ≤ volume h r n := by
    rw [List.length_append]
    have := d.length
    omega
  have he := G.links sub {d}
  rw [union_comm J,union_comm (J.image f),singleton_union,singleton_union] at he
  rw [he,D.supply.panel_rank ((H.panel sub).adjoin gd) size len,
    image_insert,image_image,List.toFinset_append,link.symm.rank_insert]
  apply fresh.preserve_cut
  exact (G.side sub).with_point (by
    rw [union_comm]
    exact on.up (union_subset_union qp (Subset.refl _)))

end Presents
end QIso.Geometry.Rank
