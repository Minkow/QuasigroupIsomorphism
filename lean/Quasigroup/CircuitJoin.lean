import Quasigroup.Circuit

/-! Join intersecting circuits within their union by two strong
eliminations. This avoids an external component theorem. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank.Circuit
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X}
    {C D E S : Finset X} {a b c : X}

theorem eliminate (one : R.Circuit C) (two : R.Circuit D)
    (ac : a ∈ C) (ad : a ∉ D) (bc : b ∈ C) (bd : b ∈ D) :
    ∃ T : Finset X, R.Circuit T ∧ a ∈ T ∧ T ⊆ (C ∪ D).erase b ∧ ∃ z ∈ T, z ∉ C := by
  let U := (C ∪ D).erase b
  have ab : a ≠ b := fun e => ad (e.symm ▸ bd)
  have au : a ∈ U := mem_erase.mpr ⟨ab,mem_union_left _ ac⟩
  have le : D.erase b ⊆ U.erase a := subset_erase.mpr
    ⟨erase_subset_erase _ subset_union_right,fun e => ad (mem_of_mem_erase e)⟩
  have h : R.Has (U.erase a) a := by
    apply (one.close ac).replace
    intro x hx
    obtain ⟨xa,xc⟩ := mem_erase.mp hx
    by_cases e : x = b
    · exact e.symm ▸ (two.close bd).up le
    exact R.member (mem_erase.mpr ⟨xa,mem_erase.mpr ⟨e,mem_union_left _ xc⟩⟩)
  obtain ⟨T,circ,at',sub⟩ := circuit_from (notMem_erase _ _) h
  rw [insert_erase au] at sub
  refine ⟨T,circ,at',sub,not_subset.mp ?_⟩
  intro tc
  have bt : b ∈ T := (one.no_proper circ tc).symm ▸ bc
  exact notMem_erase _ _ (sub bt)

theorem join_within (C D : Finset X) (b : X) (one : R.Circuit C) (two : R.Circuit D)
    (cs : C ⊆ S) (ds : D ⊆ S) (ac : a ∈ C) (bc : b ∈ C) (bd : b ∈ D) (cd : c ∈ D) :
    ∃ T ⊆ S, R.Circuit T ∧ a ∈ T ∧ c ∈ T := by
  induction S using Finset.strongInductionOn generalizing C D b with
  | _ S ih =>
    by_cases e : a ∈ D
    · exact ⟨D,ds,two,e,cd⟩
    by_cases f : c ∈ C
    · exact ⟨C,cs,one,ac,f⟩
    obtain ⟨U,cu,au,sub,z,zu,zc⟩ := one.eliminate two ac e bc bd
    have all := sub.trans (erase_subset _ _)
    have us := all.trans (union_subset cs ds)
    by_cases g : c ∈ U
    · exact ⟨U,us,cu,au,g⟩
    have zd := (mem_union.mp (all zu)).resolve_left zc
    obtain ⟨V,cv,cV,small,w,wv,wd⟩ := two.eliminate cu cd g zd zu
    have wu := (mem_union.mp (mem_of_mem_erase (small wv))).resolve_left wd
    have wc := (mem_union.mp (all wu)).resolve_right wd
    have vs := small.trans (erase_subset_erase _ (union_subset ds us))
    obtain ⟨T,ts,ct,at',tc⟩ := ih _ (erase_ssubset (ds zd)) C V w one cv
      (subset_erase.mpr ⟨cs,zc⟩) vs ac wc wv cV
    exact ⟨T,ts.trans (erase_subset _ _),ct,at',tc⟩

theorem join (one : R.Circuit C) (two : R.Circuit D) (ac : a ∈ C)
    (bc : b ∈ C) (bd : b ∈ D) (cd : c ∈ D) :
    ∃ T ⊆ C ∪ D, R.Circuit T ∧ a ∈ T ∧ c ∈ T :=
  join_within C D b one two subset_union_left subset_union_right ac bc bd cd

end QIso.Geometry.Rank.Circuit
