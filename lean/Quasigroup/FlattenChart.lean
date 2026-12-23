import Quasigroup.FlattenKey

/-! One linear equation checks a graph whose deleted slot agrees. A wrong position fails even if both axes are trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}
open Condition
open Shared (datum Data projector)

def graph (g : Chart s) (h : Chart t) : Condition (Cell s) (Cell t) :=
  if Catalog.place g = Catalog.place h then linear (projector g) (projector h) else fail

theorem graph_exact (e : Move s t) (g : Chart s) (h : Chart t) :
    Holds e.act (graph g h) ↔ e.send g = h := by
  constructor
  · intro v
    unfold graph at v
    split at v
    next p =>
      exact Catalog.identical _ _ ((Catalog.place_at e g).trans p)
        ((Shared.projector_move e g).trans ((meet_linear _ _ _).mp v))
    exact False.elim v
  rintro rfl
  rw [graph,if_pos (Catalog.place_at e g).symm,meet_linear]
  exact (Shared.projector_move e g).symm

def branch (g : Chart s) (h : Chart t)
    (L : List (Condition (Cell g.domain) (Cell h.domain))) :=
  graph g h :: L.map (raise (axis g) (axis h))

theorem meet_cons (e : X ≃+ Y) (c : Condition X Y) (L : List (Condition X Y)) :
    Meets e (c::L) ↔ Holds e c ∧ Meets e L := List.forall_mem_cons

theorem branch_exact (e : Move s t) (g : Chart s) (h : Chart t)
    (A : Formula Z g.domain) (D : Formula Z h.domain)
    (L : List (Condition (Cell g.domain) (Cell h.domain)))
    (u : ∀ a : Move g.domain h.domain, Meets a.act L ↔ A.push a = D) :
    Meets e.act (branch g h L) ↔ datum g A e = ⟨h,D⟩ := by
  rw [branch,meet_cons,graph_exact]
  constructor
  · rintro ⟨rfl,w⟩
    have z := (u _).mp ((along_graph e g L).mp w)
    rw [datum,z]
  intro m
  have h₀ : e.send g = h := congrArg Sigma.fst m
  subst h
  refine ⟨rfl,(along_graph e g L).mpr ((u _).mpr ?_)⟩
  exact eq_of_heq (Sigma.mk.inj m).2

end QIso.Flatten

