import Quasigroup.FlagStep

/-! Compile an increasing chain of subgroups to a descending list
of transporter tests. Each adjacent quotient receives one search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Schreier Short Glue
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

inductive Stages (G : Type u) [Group G] [DistribMulAction G M] (b : ℕ) :
    AddSubgroup M → AddSubgroup M → ℕ → Prop where
  | same {D : AddSubgroup M} : Stages G b D D 0
  | extend {D E W : AddSubgroup M} {n : ℕ} :
      InvariantUnder G E → D ≤ E → Bound D E b → Stages G b E W n → Stages G b D W (n+1)

variable {D E W : AddSubgroup M} {n b : ℕ}

namespace Patch
variable (P : Patch G M) (w : M)

def checks (D : AddSubgroup M) (b : ℕ) : Query G :=
  ⟨fun x => decide (P.error x ∈ D),fun x => decide (P.error x - w ∈ D),b⟩

theorem next (hd : InvariantUnder G D) (he : InvariantUnder G E) (le : D ≤ E) (price : Bound D E b) :
    Link (P.congruence he w) (P.congruence hd w) (P.checks w D b) where
  subset _ hx := le hx
  smaller _ hx := le hx
  hom _ := decide_eq_true_iff
  target _ := decide_eq_true_iff
  capacity := P.smaller hd he price

theorem compile (s : Stages G b D W n) (hd : InvariantUnder G D) (hw : InvariantUnder G W) :
    ∃ L : List (Query G), Plan (P.congruence hw w) (P.congruence hd w) L ∧
      L.length = n ∧ ∀ q ∈ L, q.bound = b := by
  induction s with
  | same => exact ⟨[],.nil _,rfl,by simp⟩
  | @extend D E W n he le price _ ih =>
    obtain ⟨L,hL,count,cap⟩ := ih he hw
    refine ⟨L++[P.checks w D b],hL.append (.cons (P.next w hd he le price) (.nil _)),
      by rw [List.length_append,count]; rfl,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with h|h
    · exact cap _ h
    obtain rfl := List.mem_singleton.mp h
    rfl

theorem first : InvariantUnder G (⊤ : AddSubgroup M) := fun _ _ _ => AddSubgroup.mem_top _
theorem last : InvariantUnder G (⊥ : AddSubgroup M) := by
  intro g x hx
  rw [AddSubgroup.mem_bot] at hx ⊢
  rw [hx,smul_zero]

theorem launch : (P.congruence first w).source = ⊤ := by
  ext g
  change P.error g ∈ (⊤ : AddSubgroup M) ↔ g ∈ (⊤ : Subgroup G)
  exact iff_of_true (AddSubgroup.mem_top _) (Subgroup.mem_top _)

theorem target (x : G) : (P.congruence last w).accepts x ↔ P.error x = w :=
  AddSubgroup.mem_bot.trans sub_eq_zero

end Patch
end QIso.Gluing
