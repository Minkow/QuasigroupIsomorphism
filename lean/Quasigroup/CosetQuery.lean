import Quasigroup.OrbitGenerators
import Quasigroup.GroupReply

/-! The runnable part of a chain of transporter tests. Each query
supplies a homogeneous test, a target test and an orbit bound.
The ambient subgroup membership test is used only for compression. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G]

structure Query (G : Type u) where
  hom : G → Bool
  target : G → Bool
  bound : ℕ

abbrev State (G : Type u) := Option (G × List G)

def start (S : List G) : State G := some (1,S)

def step (member : G → List G → Bool) (q : Query G) : State G → State G
  | none => none
  | some (r,S) =>
    let T := tour q.hom S q.bound
    match T.find? (fun t => q.target (r*t)) with
    | none => none
    | some t => some (r*t,select member (raw q.hom S T))

def run (member : G → List G → Bool) (a : State G) (P : List (Query G)) :=
  P.foldl (fun x q => step member q x) a

def reply : State G → Reply G
  | none => .no
  | some (r,S) => .yes r {g | g ∈ S}

structure Goal (G : Type u) [Group G] where
  source : Subgroup G
  accepts : G → Prop
  cosets : ∀ r, accepts r → ∀ g, accepts g ↔ r⁻¹*g ∈ source

def initial (H : Subgroup G) : Goal G :=
  ⟨H,fun x => x ∈ H,fun r hr _ =>
    ⟨fun h => H.mul_mem (H.inv_mem hr) h,fun h => by
      simpa only [mul_inv_cancel_left] using H.mul_mem hr h⟩⟩

def Goal.Matches (A : Goal G) : State G → Prop
  | none => ¬∃ x, A.accepts x
  | some (r,S) => A.accepts r ∧ groupOf S = A.source

theorem begin_ok (S : List G) : (initial (groupOf S)).Matches (start S) :=
  ⟨Subgroup.one_mem _,rfl⟩

theorem finish {A : Goal G} {s : State G} (m : A.Matches s) :
    (reply s).Correct A.accepts := by
  cases s with
  | none => exact Reply.rejected.mpr m
  | some a =>
    obtain ⟨r,S⟩ := a
    intro g
    change A.accepts g ↔ r⁻¹*g ∈ groupOf S
    rw [m.2]
    exact A.cosets r m.1 g

structure Link (A B : Goal G) (q : Query G) : Prop where
  subset : ∀ x, B.accepts x → A.accepts x
  smaller : B.source ≤ A.source
  hom : ∀ g, q.hom g = true ↔ g ∈ B.source
  target : ∀ g, q.target g = true ↔ B.accepts g
  capacity : Small A.source B.source q.bound

end QIso.Schreier
