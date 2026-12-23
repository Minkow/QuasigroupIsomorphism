import Quasigroup.FibrePassReply
import Quasigroup.LayerResult

/-! At a split, take the images of the actual input generators. In the reverse direction, obtain the entire kernel by taking the characteristic layer on one coordinate at a time. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreDrive
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
variable (s : C.Split) (l : BatchProbe.Lift s)

theorem images {G H : Type*} (f : G → H) (L : List G) :
    {x | x ∈ L.map f} = f '' {x | x ∈ L} :=
  Set.ext fun _ => List.mem_map

def top : Input s.top X n k where
  keys := t.keys.map s.q
  generate := by
    change groupOf (t.keys.map s.q) = ⊤
    rw [groupOf,images,←MonoidHom.map_closure]
    exact (congrArg (Subgroup.map s.q) t.generate).trans
      (Subgroup.map_top_of_surjective _ s.L.onto)
  cap := BatchSlice.coarse t.cap s
  plan := BatchProbe.top s t.plan l

def below (i : V.Names) := (BatchSlice.list (C.K i)).filter fun x =>
  decide (x ∈ layer C.K i)

theorem below_iff (i : V.Names) (z : C.K i) : z ∈ below (C := C) i ↔ z ∈ layer C.K i := by
  rw [below,List.mem_filter,and_iff_right (BatchSlice.present _),decide_eq_true_eq]

def extra (C : Call V a b O) := FibreLift.singles C.D (below (C := C))

theorem kernel : groupOf (extra C) = s.q.ker := by
  rw [extra,FibreLift.product C.D _ (below_iff (C := C)),s.L.kernel,Extension.denominator]
  apply congrArg (Subgroup.map C.D.shift)
  ext x
  rw [Subgroup.mem_pi,MonoidHom.mem_ker,Extension.killed]
  simp

include t in
theorem cost : (extra C).length ≤ Nat.card V.Names * n^k :=
  FibreLift.length C.D _ fun i => (List.length_filter_le _ _).trans
    ((BatchSlice.size (C.K i)).trans_le (t.cap i))

end QIso.FibreDrive

