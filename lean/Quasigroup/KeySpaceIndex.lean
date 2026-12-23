import Quasigroup.KeySpaceDual

/-! Build the coordinate dictionary once. Every stored tuple is evaluated on a single materialized basis. Querying does not repeat a greedy basis search. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

abbrev Index := List (D.V × Tuple D)

@[noinline] def index : Index D :=
  let B := basisList D
  (tuples D).map fun a => ((∑ i, D.mul (a i) (B.get i)),a)

def lookup (U : Index D) (x : D.V) : Tuple D :=
  letI := D.table.dec
  ((U.find? (fun t => decide (t.1 = x))).map Prod.snd).getD 0

theorem lookup_eq : lookup D (index D) = coord D := by
  letI := D.table.dec
  funext x
  simp only [lookup,index,List.find?_map,Function.comp_def,Option.map_map]
  change (((tuples D).find? (fun a => decide (value D a = x))).map (fun a => a)).getD 0 = _
  rw [coord]
  cases (tuples D).find? (fun a => decide (value D a = x)) <;> rfl

include M in
theorem index_count : (index D).length = D.table.entries.length := by
  rw [index,List.length_map,tuple_count D M]

def functional (U : Index D) (a : Tuple D) (x : D.V) :=
  let v := lookup D U x
  ∑ i, D.mul (v i) (a i)

theorem functional_eq : functional D (index D) = row D := by
  funext a x
  simp only [functional,lookup_eq,row]

end QIso.KeySpace

