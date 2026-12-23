import Quasigroup.Active

/-! A homogeneous row system, its restriction to smaller independent
coordinate groups, and its image in a coordinatewise quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w a b
variable {I : Type u} {K : I → Type v} {M : I → Type w}
    [∀ i, Group (K i)] [∀ i, Group (M i)]
    {L : Subgroup (∀ i, K i)} {o : I}

variable {J : Type a} {strip : J → Finset I}

abbrev Tuple (K : I → Type v) (S : Finset I) := ∀ i : ↥S, K i.val

def onRow (π : ∀ i, K i →* M i) (S : Finset I) : Tuple K S →* Tuple M S :=
  product fun i : ↥S => π i.val

def read (K : I → Type v) [∀ i, Group (K i)] (S : Finset I) :
    (∀ i, K i) →* Tuple K S where
  toFun x i := x i.val
  map_one' := rfl
  map_mul' _ _ := rfl

structure System (K : I → Type v) [∀ i, Group (K i)] (strip : J → Finset I) where
  rows : ∀ j, Subgroup (Tuple K (strip j))

namespace System
variable (A : System K strip)
def solution (x : ∀ i, K i) := ∀ j, read K (strip j) x ∈ A.rows j

def kernel : Subgroup (∀ i, K i) :=
  ⨅ j, (A.rows j).comap (read K (strip j))

theorem member (x : ∀ i, K i) : x ∈ A.kernel ↔ A.solution x := by
  simp only [kernel,Subgroup.mem_iInf,Subgroup.mem_comap,solution]

def Full := ∀ j, Subdirect (A.rows j)

def region (π : ∀ i, M i →* K i) : System M strip where
  rows j := (A.rows j).comap (onRow π (strip j))

def coarse (π : ∀ i, K i →* M i) : System M strip where
  rows j := (A.rows j).map (onRow π (strip j))

theorem region_iff (π : ∀ i, M i →* K i) (x : ∀ i, M i) :
    (A.region π).solution x ↔ A.solution (product π x) := Iff.rfl

theorem project_solution (π : ∀ i, K i →* M i) {x : ∀ i, K i} (ok : A.solution x) :
    (A.coarse π).solution (product π x) :=
  fun j => Subgroup.mem_map_of_mem _ (ok j)

theorem region_only {j : J} {o : ↥(strip j)} (r : Only (A.rows j) o) (π : ∀ i, M i →* K i)
    (inj : ∀ i, Function.Injective (π i)) : Only ((A.region π).rows j) o :=
  r.restrict (fun i : ↥(strip j) => π i.val) (fun i => inj i.val) le_rfl

theorem coarse_only [∀ i, Finite (K i)] {j : J} {o : ↥(strip j)}
    (r : Only (A.rows j) o) (p : ℕ) (π : ∀ i, K i →* M i)
    (ker : ∀ i, (π i).ker = Socle.selected p (K i)) (full : A.Full) :
    Only ((A.coarse π).rows j) o :=
  r.coarse (full j) p (fun i : ↥(strip j) => π i.val) (fun i => ker i.val)

end System
end QIso.Glue.Active
