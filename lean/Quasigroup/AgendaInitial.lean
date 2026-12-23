import Quasigroup.AgendaSpace
import Quasigroup.LocatedTransport

/-! Generate the initial known table from one point. Any genuine isomorphism restricts to a matching of the initial stages. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}
open Geometry.Stage
variable {b : Setup α n z s} {k : ℕ}

def first (P : Table α) (x : α) : Stage P where
  S := univ.filter fun y => y ∈ P.gen {x}
  present := ⟨x,mem_filter.mpr ⟨mem_univ _,P.seed _ (Set.mem_singleton _)⟩⟩
  closed := fun _ _ a b => mem_filter.mpr
    ⟨mem_univ _,P.gen_closed _ (mem_filter.mp a).2 (mem_filter.mp b).2⟩

theorem initial_set (P : Table α) (x : α) : (↑(first P x).S : Set α) = P.gen {x} :=
  Set.ext fun _ => mem_filter.trans (and_iff_right (mem_univ _))

def starts {f : α ≃ β} (t : P.Iso Q f) (x : α) :
    (first P x).Arrow (first Q (f x)) where
  e := f
  iso := t
  carrier := by
    rw [initial_set,initial_set,P.gen_map Q t,Set.image_singleton]

def initial (P : Table α) (x : α) : Config P := pos (first P x) []

theorem initial_proper (P : Table α) (b : Setup α n z s) (x : α) : (initial P x).Proper s :=
  empty_stack _ b.upper

def agenda (P : Table α) (b : Setup α n z s) (x : α) : Route n z (initial P x) :=
  Route.choose b (initial_proper P b x)

theorem Route.space (b : Setup α n z s) (h : C.Proper s) (r : Route n z C) :
    r.retained ≤ 2*s.d ∧ r.kept ≤ 2*s.z ∧ r.fieldBits ≤ 50*s.z^2 := by
  obtain ⟨a',m,c⟩ := r.ledger b h
  have t := (C.state h).range.1
  change 0 ≤ C.stage.level at t
  have y : r.kept ≤ 2*s.z := by
    apply le_of_mul_le_mul_right _ s.dpos
    rw [← mul_div_assoc] at m
    linarith [(div_le_iff₀ (show 0 < 2*s.z by linarith [s.zpos])).mp m,
      mul_nonneg t s.zpos.le]
  exact ⟨by linarith,y,by linarith [mul_le_mul_of_nonneg_right y s.zpos.le]⟩

theorem Route.initial_cost (b : Setup α n z s) {x : α} (r : Route n z (initial P x)) :
    0 < r.width ∧ Real.logb 2 n + Real.logb 2 r.width + r.length + 1 ≤
      (2*s.a+9)*s.d^2/s.z := by
  have p := initial_proper P b x
  obtain ⟨w,g⟩ := r.cost b p
  have e := g.trans (Stack.initial_budget _ rfl)
  refine ⟨w,le_trans ?_ (Stack.cap_bound s)⟩
  rw [← b.d_eq]
  unfold Stack.cap
  linarith

end QIso.Agenda

