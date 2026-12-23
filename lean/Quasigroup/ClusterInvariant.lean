import Quasigroup.ClusterEquivariant
import Quasigroup.ClusterListed

/-! The full computed set of graph centers transports under independent changes of basis on the two sides. -/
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

attribute [local instance] Interpolate.homEq

omit h t fx fy fu fv [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem graph_ext {L M : X →+ Y} (e : L.graph = M.graph) : L = M := by
  ext x
  have h : (x,M x) ∈ M.graph := AddMonoidHom.mem_graph.mpr rfl
  rw [← e] at h
  exact AddMonoidHom.mem_graph.mp h

theorem centers_equiv (d : Clear A R xs ys (R^(4*r))) :
    Paired a b (centers A R xs ys (R^(4*r))) (centers B R us vs (R^(4*r))) := by
  have td := transfer a b h t
  have dd := (clear_iff a b h t fx fy fu fv).mp d
  have single {F C} (m : F ∈ parts A R) (n : C ∈ parts B R) (v : Paired a b F C) :
      act a b (readHom (table F xs ys (R^(4*r)))) =
        readHom (table C us vs (R^(4*r))) := by
    apply graph_ext
    rw [← conjugate,central t fx fy d m,central td fu fv dd n,middle a b v]
  intro L
  rw [centers,centers,mem_image,mem_image,blocks_eq,blocks_eq]
  constructor
  · rintro ⟨F,m,rfl⟩
    obtain ⟨C,n,v⟩ := match_part a b h m
    exact ⟨C,n,(single m n v).symm⟩
  rintro ⟨C,n,e⟩
  obtain ⟨F,m,v⟩ := part_surj a b h n
  exact ⟨F,m,(act a b).injective ((single m n v).trans e)⟩

end QIso.Cluster

