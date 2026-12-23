import Quasigroup.ClusterMove
import Quasigroup.ClusterDual

/-! The annihilator test and simultaneous vanishing of the two defect lists are invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  (a : X ≃+ U) (b : Y ≃+ V) {A F : Finset (X →+ Y)} {B C : Finset (U →+ V)}
  {R : ℕ}
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
  {xs : List X} {ys : List Y} {us : List U} {vs : List V} {p r : ℕ}
  (h : Paired a b A B) (t : Tight A p r R)
  (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys) (fu : ∀ u, u ∈ us) (fv : ∀ v, v ∈ vs)
include h t fx fy fu fv

theorem error_iff (c : ZMod (Fintype.card X) ≃+ ZMod (Fintype.card U))
    (f : X → ZMod (Fintype.card X)) :
    f ∈ errors A R xs ys (R^(4*r)) ↔
    AddEquiv.arrowCongr a.toEquiv c f ∈ errors B R us vs (R^(4*r)) := by
  rw [errors,errors,mem_biUnion,mem_biUnion,blocks_eq,blocks_eq]
  have single {F C} (m : F ∈ parts A R) (n : C ∈ parts B R) (v : Paired a b F C) :
      f ∈ Median.tests xs (table F xs ys (R^(4*r))) ↔
      AddEquiv.arrowCongr a.toEquiv c f ∈ Median.tests us (table C us vs (R^(4*r))) := by
    apply dual_iff a b c fx fu (batch_spec t fx fy m)
      (batch_spec (transfer a b h t) fu fv n) (moved a b h t fx fy fu fv m n v)
    intro x
    change c (f (a.symm (a x))) = _
    rw [AddEquiv.symm_apply_apply]
  constructor
  · rintro ⟨F,m,e⟩
    obtain ⟨C,n,v⟩ := match_part a b h m
    exact ⟨C,n,(single m n v).mp e⟩
  rintro ⟨C,n,e⟩
  obtain ⟨F,m,v⟩ := part_surj a b h n
  exact ⟨F,m,(single m n v).mpr e⟩

theorem clear_iff :
    Clear A R xs ys (R^(4*r)) ↔ Clear B R us vs (R^(4*r)) := by
  let c := (ZMod.ringEquivCongr (Fintype.card_congr a.toEquiv)).toAddEquiv
  let e := AddEquiv.arrowCongr a.toEquiv c
  have v := output_iff a b h t fx fy fu fv
  have j := error_iff a b h t fx fy fu fv c
  constructor
  · intro z
    constructor
    · intro w m
      obtain ⟨y,rfl⟩ := b.surjective w
      rw [z.1 y ((v y).mpr m),map_zero]
    intro g w
    obtain ⟨f,rfl⟩ := e.surjective g
    rw [z.2 f ((j f).mpr w),map_zero]
  intro z
  exact ⟨fun y m => b.injective ((z.1 _ ((v y).mp m)).trans (map_zero b).symm),
    fun f m => e.injective ((z.2 _ ((j f).mp m)).trans (map_zero e).symm)⟩

end QIso.Cluster

