import Quasigroup.FibreArcMask
import Quasigroup.FibreSizeSimple

/-! List actual shifts by scanning the disjoint union of the simple factors. Distinct probes of the same component need not produce distinct shifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Glue Glue.Active Finset
universe u v w t r
variable {I : Type u} {K : I → Type u} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {A : System K strip}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable (F : SimpleBuild K) [Fintype I] [Nonempty J] (h : A.Full)
variable [∀ i, Fintype (F.Factor i)] {T : Test F.Factor} (t : Sound T (F.initial h 1))

def move (D : Extension K π) (T : Test F.Factor) (z : Σ i, F.Factor i) :=
  (F.flat D).shift (probe T z)

def moves (D : Extension K π) (T : Test F.Factor) : Finset H :=
  (univ.filter (use T · = true)).image (move F D T)

omit [Nonempty J] in
theorem mapped (z : Σ i, F.Factor i) (x : A.kernel) (e : probe T z = F.values x) :
    move F D T z = D.shift x.val := by
  unfold move
  rw [e]
  change D.shift (F.pack.symm (F.pack x.val)) = _
  rw [MulEquiv.symm_apply_apply]

include t in
theorem changes (D : Extension K π) :
    {x | x ∈ (moves F D T).toList} = F.changes h D := by
  ext x
  simp only [Set.mem_setOf_eq,mem_toList,moves,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨m,em⟩ := hit_single F h t z hz
    exact ⟨_,⟨m,rfl⟩,(mapped F _ _ em).symm⟩
  · rintro ⟨y,⟨m,rfl⟩,rfl⟩
    obtain ⟨z,hz,em⟩ := all_single F h t m
    exact ⟨z,hz,mapped F _ _ em⟩

omit [Nonempty J] in
theorem move_count (D : Extension K π) (T : Test F.Factor) :
    (moves F D T).toList.length ≤ ∑ i, Nat.card (K i) := by
  rw [length_toList,moves]
  refine card_image_le.trans ((card_filter_le ..).trans ?_)
  rw [card_univ,←Nat.card_eq_fintype_card]
  exact FibreSize.all_factors F

end QIso.FibreArc

