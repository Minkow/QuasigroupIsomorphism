import Quasigroup.IsolationTour
import Quasigroup.ScalarOrbitGoal
import Quasigroup.StateImage
import Quasigroup.RecordProcedures
import Quasigroup.TranslationRoute

/-! Keep the source coloring unchanged and shift the target by the left representative. A successful answer includes all generators of the homogeneous branch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Short Schreier Glue Shifts
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {S : List G} {test : G → Bool} {member : G → List G → Bool}

def restrictBoard (H : Subgroup G) (D : Board G) (r : G) : Board H where
  X := D.X
  small := D.small
  act := MulAction.compHom D.X H.subtype
  source := D.source
  target x := D.target (r • x)

theorem restrict_match (D : Board G) (r : G) (x : H) :
    (restrictBoard H D r).Match x ↔ D.Match (r*x.val) := by
  apply forall_congr'
  intro y
  change D.X at y
  change D.source y = D.target (r • (x.val • y)) ↔ _
  rw [mul_smul]

theorem restrict_weight (D : Board G) (r : G) (k : ℕ) :
    (restrictBoard H D r).weight k = D.weight k := rfl

variable (D : Board G) (solve : ∀ r : G, (restrictBoard H D r).Answer)

def branch (r : G) : State G :=
  Records.shift r (Sims.push H.subtype (solve r).val)

theorem branch_iff (r g : G) :
    (reply (branch D solve r)).denotes g ↔ D.Match g ∧ r⁻¹*g ∈ H := by
  rw [branch,Records.shift_eq,Sims.push_iff]
  constructor
  · rintro ⟨x,m,e⟩
    have q := (restrict_match D r x).mp (((solve r).property x).mpr m)
    change x.val = _ at e
    rw [e,mul_inv_cancel_left] at q
    exact ⟨q,e ▸ x.property⟩
  rintro ⟨h,m⟩
  refine ⟨⟨_,m⟩,((solve r).property _).mp ((restrict_match D r _).mpr ?_),rfl⟩
  change D.Match (r*(r⁻¹*g))
  rwa [mul_inv_cancel_left]

theorem union (q : Tour H b) :
    (reply (Records.join (q.reps.map (branch D solve)))).Correct D.Match := by
  apply Records.union_correct (ScalarOrbit.goal G D.source D.target)
  intro g
  constructor
  · intro h
    obtain ⟨t,m,u⟩ := q.cover g
    exact ⟨_,List.mem_map.mpr ⟨t,m,rfl⟩,(branch_iff D solve _ g).mpr ⟨h,u⟩⟩
  rintro ⟨a,m,h⟩
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact ((branch_iff D solve t g).mp h).1

end QIso.Isolation

