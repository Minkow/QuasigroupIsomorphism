import Quasigroup.ReadingTransfer
import Quasigroup.LocalRank

/-! A single rank on codes up to the truncation. A common family on
a larger set can be used to read every one of its sublists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Supply
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (H : R.Supply h r n) {I J : Finset (R.Code h r)} {V W : List X}
    {f : R.Code h r → X}

def value (H : R.Supply h r n) (I : Finset (R.Code h r)) : ℕ :=
  if small : I.card ≤ n+1 then
    let u := H.exists_reading small
    let V := Classical.choose u
    let f := Classical.choose (Classical.choose_spec u)
    (R.cut V.toFinset).r (I.image f)
  else 0

theorem at_family (small : I.card ≤ n+1) (len : V.length ≤ volume h r n)
    (F : Realizes I V f) :
    (R.cut V.toFinset).r (I.image f) = H.value I := by
  rw [value,dif_pos small]
  have e := Classical.choose_spec (Classical.choose_spec (H.exists_reading small))
  exact H.agree small len e.1 F e.2

theorem local_rank : LocalRank n H.value := by
  intro I small
  obtain ⟨V,f,nv,F⟩ := H.exists_reading small
  exact ⟨(R.cut V.toFinset).pull f,
    fun J le => H.at_family ((card_le_card le).trans small) nv (F.restrict le)⟩

/-- Rank of completed points. Different codes for the same point are
parallel. The quotient into simple points can be taken afterwards. -/
def joint (H : R.Supply h r n) : Rank (R.Code h r) := H.local_rank.closure.rank

theorem read (small : I.card ≤ n) (len : V.length ≤ volume h r n) (F : Realizes I V f) :
    H.joint.r I = (R.cut V.toFinset).r (I.image f) :=
  (H.local_rank.realizes small).trans
    (H.at_family (small.trans (Nat.le_succ _)) len F).symm

theorem direct (small : I.card ≤ n) (len : W.length ≤ volume h r n)
    (all : ∀ c ∈ I, c.U.toFinset ⊆ W.toFinset) (old : R.Adds (base I) W) :
    H.joint.r I = (R.cut W.toFinset).r (I.image Code.pt) := by
  have lo := small.trans (Nat.le_succ _)
  have cap : (W.toFinset ∪ data I).card ≤ inputSize h r n := by
    have := card_union_le W.toFinset (data I)
    have := W.toFinset_card_le
    have := initial_size lo
    unfold inputSize
    omega
  obtain ⟨V,f,v,g,F⟩ := H.choose lo subset_union_right cap
  rw [H.read small v F]
  exact F.old all old (g.weaken (union_subset_union (Subset.refl _) (base_data I)))

def point (H : R.Supply h r n) := original R h H.support

theorem point_injective : Function.Injective H.point := original_inj R h H.support

theorem original_rank {S : Finset X} (size : S.card ≤ n) :
    H.joint.r (S.image H.point) = R.r S := by
  rw [H.direct (card_image_le.trans size) (W := []) (Nat.zero_le _) _ (adds_nil _ _),
    List.toFinset_nil,cut_empty,image_image]
  · change R.r (S.image id) = _
    rw [image_id]
  · intro c hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    exact Subset.refl _

theorem original_has {S : Finset X} (size : S.card < n) (x : X) :
    H.joint.Has (S.image H.point) (H.point x) ↔ R.Has S x := by
  rw [Has,Has,← image_insert,H.original_rank ((card_insert_le _ _).trans size),
    H.original_rank size.le]

end QIso.Geometry.Rank.Supply
