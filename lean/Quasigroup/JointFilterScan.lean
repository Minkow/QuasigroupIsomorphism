import Quasigroup.JointFilterStep

/-! Transport through a separating list of representations of a group. Covers mixed characteristics and repetitions. -/
set_option autoImplicit false
namespace QIso.JointFilter
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}
variable {K : I → Type v} [∀ i, Group (K i)] (π : ∀ i, G →* K i)
    (up : ∀ i, Lifts G (K i)) (solve : ∀ i, Solver (K i)) (test : Test G)

def fold (L : List I) (s : State (Double G)) :=
  L.foldl (fun q i => visit (π i) (up i) (solve i) test q) s

def compute (L : List I) (s t : State G) :=
  Sims.push (MonoidHom.fst G G) (fold π up solve test L (MatrixMeet.rectangle s t))

variable (ok : ∀ i S, Sims.Exact (up i S) (project (π i)) S)
    (good : ∀ i, Good (solve i))
    (decides : ∀ g S, test g S = true ↔ g ∈ groupOf S)
include ok good decides

theorem fold_iff (L : List I) (s : State (Double G)) (g : Double G) :
    (reply (fold π up solve test L s)).denotes g ↔
      (reply s).denotes g ∧ ∀ i ∈ L, π i g.1 = π i g.2 := by
  induction L generalizing s with
  | nil => simp [fold]
  | cons i L ih =>
    rw [show fold π up solve test (i::L) s =
      fold π up solve test L (visit (π i) (up i) (solve i) test s) from rfl,
      ih,visit_iff _ _ _ _ (ok i) (good i) decides,List.forall_mem_cons,and_assoc]

theorem correct (L : List I) (sep : ∀ g h, (∀ i ∈ L, π i g = π i h) → g = h)
    (s t : State G) :
    (reply (compute π up solve test L s t)).Correct
      (fun g => (reply s).denotes g ∧ (reply t).denotes g) := by
  intro g
  rw [compute,Sims.push_iff]
  simp only [fold_iff π up solve test ok good decides,MatrixMeet.rectangle_iff]
  constructor
  · intro h
    exact ⟨(g,g),⟨h,fun _ _ => rfl⟩,rfl⟩
  rintro ⟨⟨x,y⟩,⟨⟨a,b⟩,h⟩,rfl⟩
  have e : x = y := sep x y h
  subst y
  exact ⟨a,b⟩

end QIso.JointFilter

