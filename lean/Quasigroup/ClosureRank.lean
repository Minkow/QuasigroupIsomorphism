import Quasigroup.ShortClosure
import Quasigroup.FreshList

/-! From exchange to a rank on the full finite ground set, saturated
at the prescribed truncation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.ShortClosure
open Finset
universe u
variable {A : Type u} [DecidableEq A] {n : ℕ}
    (C : ShortClosure A n) {I S T : Finset A} {a : A}

theorem span_size (small : S.card < n) (hi : C.Free I) (span : ∀ a ∈ I, a ∈ C.cl S) :
    I.card ≤ S.card := by
  let E := (S ∪ I).powerset.filter fun T => T.card ≤ S.card ∧ C.cl T = C.cl S
  obtain ⟨T,t,hmax⟩ := exists_max_image E (fun U => (I ∩ U).card)
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,le_rfl,rfl⟩⟩
  obtain ⟨sub,le,eq⟩ := mem_filter.mp t
  suffices I ⊆ T from (card_le_card this).trans le
  by_contra fail
  obtain ⟨a,ia,ta⟩ := not_subset.mp fail
  obtain ⟨b,bt,bi,ex⟩ := C.trade (le.trans_lt small) hi ia ta (by rw [eq]; exact span a ia)
  let U := insert a (T.erase b)
  have low : U.card ≤ T.card := (card_insert_le _ _).trans (card_lt_card (erase_ssubset bt))
  have ue : U ∈ E := mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_union_right _ ia) ((erase_subset _ _).trans (mem_powerset.mp sub))),
    low.trans le,ex.trans eq⟩
  have inc : I ∩ T ⊆ I ∩ U := by
    intro x hx
    obtain ⟨xi,xt⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨xi,mem_insert_of_mem (mem_erase.mpr ⟨fun h => bi (h ▸ xi),xt⟩)⟩
  have strict : I ∩ T ⊂ I ∩ U := (ssubset_iff_of_subset inc).mpr
    ⟨a,mem_inter.mpr ⟨ia,mem_insert_self _ _⟩,fun h => ta (mem_inter.mp h).2⟩
  exact (card_lt_card strict).not_ge (hmax U ue)

theorem augment (h : C.Free S) (k : C.Free T) (lt : S.card < T.card) :
    ∃ t ∈ T, t ∉ S ∧ C.Free (insert t S) := by
  have small := lt.trans_le k.1
  have z : ¬ ∀ t ∈ T, t ∈ C.cl S := fun span => lt.not_ge (C.span_size small k span)
  push_neg at z
  obtain ⟨t,ht,out⟩ := z
  exact ⟨t,ht,fun he => out (C.mem h.1 he),C.push h small out⟩

def family : Family A := ⟨C.Free,C.free_empty,C.subset,C.augment⟩
abbrev rank : Rank A := C.family.rank

theorem free_rank : C.Free I ↔ C.rank.r I = I.card := C.family.ind_iff

theorem trunc (S : Finset A) : C.rank.r S ≤ n := by
  obtain ⟨B,_,h,e⟩ := C.family.basis S
  exact e.symm.le.trans (show C.Free B from h).1

theorem insert_all (size : T.card ≤ n) (le : S ⊆ T) (span : ∀ t ∈ T, t ∈ C.cl S) :
    C.cl T = C.cl S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm e le]
    obtain ⟨a,at',as'⟩ := not_subset.mp e
    have lt := erase_ssubset at'
    have small := (card_lt_card lt).trans_le size
    have s : S ⊆ T.erase a := fun x hx => mem_erase.mpr
      ⟨fun h => as' (h ▸ hx),le hx⟩
    have eq := ih (T.erase a) lt small.le s (fun t ht => span t (erase_subset _ _ ht))
    have h := C.fix small (show a ∈ C.cl (T.erase a) by rw [eq]; exact span a at')
    rw [insert_erase at',eq] at h
    exact h

theorem basis_closure (size : S.card ≤ n) :
    ∃ I ⊆ S, C.Free I ∧ I.card = C.rank.r S ∧ C.cl I = C.cl S := by
  obtain ⟨I,le,h,e⟩ := C.family.basis S
  refine ⟨I,le,h,e,(C.insert_all size le ?_).symm⟩
  intro a ha
  by_contra out
  have new : a ∉ I := fun h => out (C.mem ((card_le_card le).trans size) h)
  have lt := card_lt_card ((ssubset_iff_of_subset le).mpr ⟨a,ha,new⟩)
  have up := C.family.upper (C.push h (lt.trans_le size) out) (insert_subset ha le)
  rw [card_insert_of_notMem new] at up
  omega

theorem rank_has (size : S.card < n) : C.rank.Has S a ↔ a ∈ C.cl S := by
  obtain ⟨I,le,h,e,eq⟩ := C.basis_closure size.le
  have small := (card_le_card le).trans_lt size
  constructor
  · intro dep
    by_contra out
    have fresh : a ∉ C.cl I := by rwa [eq]
    have new : a ∉ I := fun ha => fresh (C.mem h.1 ha)
    have up : (insert a I).card ≤ C.rank.r (insert a S) :=
      C.family.upper (C.push h small fresh) (insert_subset_insert _ le)
    rw [card_insert_of_notMem new,show C.rank.r (insert a S) = C.rank.r S from dep] at up
    omega
  · intro mem
    obtain ⟨B,sub,bi,be⟩ := C.family.basis (insert a S)
    apply le_antisymm _ (C.rank.mono (subset_insert _ _))
    rw [← e]
    refine be.symm.le.trans (C.span_size small bi ?_)
    intro b hb
    rw [eq,← C.fix size mem]
    exact C.mem ((card_insert_le _ _).trans size) (sub hb)

end QIso.Geometry.ShortClosure
