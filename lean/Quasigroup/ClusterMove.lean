import Quasigroup.ClusterTransfer
import Quasigroup.ClusterBudget

/-! Coordinate changes on the computed tables transport the entire vertical defect list. -/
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

theorem moved (m : F ∈ parts A R) (n : C ∈ parts B R) (v : Paired a b F C) (x : X) (y : Y) :
    (x,y) ∈ table F xs ys (R^(4*r)) ↔ (a x,b y) ∈ table C us vs (R^(4*r)) := by
  rw [batch_spec t fx fy m _,batch_spec (transfer a b h t) fu fv n _,← middle a b v,
    Median.transport,AddSubgroup.mem_map_equiv]
  change _ ↔ (a.symm (a x),b.symm (b y)) ∈ Median.middle F
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

theorem output_iff (y : Y) :
    y ∈ outputs A R xs ys (R^(4*r)) ↔ b y ∈ outputs B R us vs (R^(4*r)) := by
  rw [outputs,outputs,mem_biUnion,mem_biUnion,blocks_eq,blocks_eq]
  have single {F C} (m : F ∈ parts A R) (n : C ∈ parts B R) (v : Paired a b F C) :
      y ∈ Median.values (table F xs ys (R^(4*r))) ↔
      b y ∈ Median.values (table C us vs (R^(4*r))) := by
    rw [Median.value_iff (batch_spec t fx fy m) _,
      Median.value_iff (batch_spec (transfer a b h t) fu fv n) _,
      Median.mem_vertical,Median.mem_vertical,← batch_spec t fx fy m _,
      ← batch_spec (transfer a b h t) fu fv n _,moved a b h t fx fy fu fv m n v,map_zero]
  constructor
  · rintro ⟨F,m,e⟩
    obtain ⟨C,n,v⟩ := match_part a b h m
    exact ⟨C,n,(single m n v).mp e⟩
  rintro ⟨C,n,e⟩
  obtain ⟨F,m,v⟩ := part_surj a b h n
  exact ⟨F,m,(single m n v).mpr e⟩

end QIso.Cluster

