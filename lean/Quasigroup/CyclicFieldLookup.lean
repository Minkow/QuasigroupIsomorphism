import Quasigroup.CyclicFieldTable

/-! A concrete scalar action by a lookup in the recorded graph. The formula is total, and on valid keys there is exactly one contributing summand. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable (a : X) (U : List X)

def value (T : List (Row X)) (b z : X) :=
  match T.find? (fun r => decide (r.key = b)) with
  | none => (0:X)
  | some r => ∑ t ∈ r.points, if t.1 = z then t.2 else 0

variable (gen : groupOf S = ⊤) (cyc : Spans G a)
include gen cyc

theorem evaluate (m : y ∈ scalars S a U) (z : X) :
    value (records S a U) y z = hom S a y gen cyc ((scalar_iff S a).mp m).2 z := by
  let ok := ((scalar_iff S a).mp m).2
  rw [value]
  split
  · rename_i h
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
    exact False.elim (by simpa using List.find?_eq_none.mp h r k)
  · rename_i r h
    have key : r.key = y := by simpa only [decide_eq_true_eq] using List.find?_some h
    have eq := ((row_iff S a).mp (List.mem_of_find?_eq_some h)).2.1
    rw [key] at eq
    rw [eq]
    have hit : (z,hom S a y gen cyc ok z) ∈ pairs S a y := entry S a y gen cyc ok z
    rw [Finset.sum_eq_single (z,hom S a y gen cyc ok z)]
    · simp
    · intro t ht ne
      exact if_neg (fun e => ne (inj S a y gen cyc ok ht hit e))
    · exact fun h => (h hit).elim

theorem endo (f : X →+ X) (eq : ∀ (g : G) z, f (g • z) = g • f z)
    (mem : f a ∈ U) (z : X) : value (records S a U) (f a) z = f z := by
  have h := (scalar_iff S a).mpr ⟨mem,accepted S a f eq⟩
  rw [evaluate S a U gen cyc h,recovers S a gen cyc f eq]
end QIso.CyclicField

