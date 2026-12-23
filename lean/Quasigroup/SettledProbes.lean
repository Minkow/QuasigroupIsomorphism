import Quasigroup.LineProbes

/-! The tests can be evaluated provisionally in any way on rows
that do not yet satisfy the closure and exchange rules. Only the
values on settled rows enter the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Rank Prefix
universe u
variable {Ω : Type u} [DecidableEq Ω] {A : Finset Ω} {k b C s : ℕ}

abbrev Provisional (A : Finset Ω) (b C : ℕ) :=
  Rows Ω → Kind b C → List (↥A) → List (↥A) → Prop

def system (A : Finset Ω) (k b C s : ℕ) (other : Provisional A b C) :
    Catalogue A (Kind b C) where
  u := params
  l := arityV
  check F :=
    if h : ∃ D : Stable A s, D.F = F then check h.choose.ambient k else other F

theorem check_stable (D : Stable A s) (other : Provisional A b C) :
    (system A k b C s other).check D.F = check D.ambient k := by
  have e : ∃ U : Stable A s, U.F = D.F := ⟨D,rfl⟩
  have same : e.choose = D := by
    have eq := e.choose_spec
    generalize e.choose = E at eq ⊢
    cases E
    cases D
    congr
  unfold system
  dsimp only
  rw [dif_pos e,same]

theorem receives {other : Provisional A b C} (D : Stable A s) (len : b+3 ≤ s/5)
    (tested : ∀ a P, List.length P = params a →
      D.Captured C (params a) (arityV a) P.toFinset ((system A k b C s other).check D.F a P)) :
    Passed D.ambient k b C := by
  intro a P size
  have e := tested a P size
  rw [check_stable] at e
  exact Stable.captures (Nat.div_le_self _ _) e
    ((Nat.add_le_add_right (P.toFinset_card_le.trans_eq size) _).trans ((arity a).trans len))

theorem root_mem [Fintype Ω] (U : Updates Ω) (A : Finset Ω) (C s j : ℕ) (S : Finset Ω) :
    U.zero ∈ U.run A C s j S := by
  induction j with
  | zero => exact mem_insert_self _ _
  | succ j ih => rw [Updates.step]; exact U.grow A C s _ S ih

variable [Fintype Ω]

def Checks (A : Finset Ω) (k b C s : ℕ) (z : Ω) (g : Ω → Ω → Finset Ω)
    (other : Provisional A b C) :=
  ∀ t < Fintype.card Ω^(s+2), (system A k b C s other).Pass C s z g t

def finalRows (A : Finset Ω) (k b C s : ℕ) (z : Ω) (g : Ω → Ω → Finset Ω)
    (other : Provisional A b C) :=
  ((system A k b C s other).machine C s z g).run A C s (Fintype.card Ω^(s+2))

theorem later {U : Updates Ω} {j : ℕ} {D : Stable A s}
    (eq : D.F = U.run A C s j) (fixed : U.next A C s D.F = D.F)
    {t : ℕ} (le : j ≤ t) : D.F = U.run A C s t := by
  induction le with
  | refl => exact eq
  | step _ ih => rw [Updates.step,← ih,fixed]

theorem settled {z : Ω} {g : Ω → Ω → Finset Ω} {other : Provisional A b C}
    (hc : 10 ≤ C) (len : b+3 ≤ s/5) (room : (b+3)^2 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card) (width : ∀ i j, (g i j).card ≤ 3*C)
    (all : Checks A k b C s z g other) :
    ∃ D : Stable A s, D.F = finalRows A k b C s z g other ∧ D.Bounded C ∧ Passed D.ambient k b C ∧
      (∀ S, z ∈ D.F S) ∧
      (∀ S : Finset Ω, S.card ≤ s → ∀ x ∈ D.F S, ∀ y ∈ D.F S, g x y ⊆ D.F S) := by
  have count := Catalogue.formats (b := b) (I := Kind b C) (C := C) (s := s)
    (by omega) (by omega) (formats _ _).le
  obtain ⟨j,hj,D,eq,fixed,bounded,closed,cap⟩ := Catalogue.stabilization
    z g hc (by omega) room big width count arity all
  refine ⟨D,later eq fixed hj,bounded,receives D len cap,fun S => ?_,closed⟩
  rw [eq]
  exact root_mem _ A C s j S

end QIso.Geometry.Probe
