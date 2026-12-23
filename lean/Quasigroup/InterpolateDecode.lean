import Quasigroup.InterpolateHull

/-! Recovery from labeled generators by closing their graph. Bad labels may give arbitrary answers and are filtered later. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]

def input (s : List (X × Y)) := s.map Prod.fst

def matchesOn (f : X →+ Y) (s : List (X × Y)) : Prop :=
  ∀ p ∈ s, f p.1 = p.2

def decode (s : List (X × Y)) (x : X) : Y :=
  ∑ p ∈ (hull s).filter (fun p => p.1 = x), p.2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem projection (s : List (X × Y)) :
    (gen s).map (AddMonoidHom.fst X Y) = gen (input s) := by
  rw [gen,AddMonoidHom.map_closure,gen]
  congr 1
  ext x
  simp [input]

variable {s : List (X × Y)} {f : X →+ Y} (ok : matchesOn f s)
include ok

theorem subgraph {p : X × Y} (h : p ∈ hull s) : f p.1 = p.2 := by
  have q : gen s ≤ f.graph :=
    (AddSubgroup.closure_le _).mpr fun u e => AddMonoidHom.mem_graph.mpr (ok u e)
  exact AddMonoidHom.mem_graph.mp (q ((hull_iff _ _).mp h))

theorem decode_correct {x : X} (h : x ∈ gen (input s)) : decode s x = f x := by
  rw [← projection] at h
  obtain ⟨p,hp,rfl⟩ := AddSubgroup.mem_map.mp h
  have e := (hull_iff _ _).mpr hp
  have a := subgraph ok e
  change decode s p.1 = _
  unfold decode
  refine (sum_eq_single_of_mem (s := (hull s).filter (fun z => z.1 = p.1))
    (f := Prod.snd) p (mem_filter.mpr ⟨e,rfl⟩) ?_).trans a.symm
  intro q hq ne
  obtain ⟨m,v⟩ := mem_filter.mp hq
  exact (ne (Prod.ext v (by rw [← subgraph ok m,v,a]))).elim

end QIso.Interpolate

