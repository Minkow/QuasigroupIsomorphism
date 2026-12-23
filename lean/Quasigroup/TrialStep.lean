import Quasigroup.BoundedList

/-! The mathematical selection rule on an actual subgroup lattice.
The step function takes only the input law, the current group and
the trial budget. It has no access to the greatest optimizer. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law Prob
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G] [Fintype G]
  {U V A : AddSubgroup G}

theorem Prob.nested (h : U ≤ V) : flat U + flat V = flat V := by
  rw [flat,flat,add_of]
  apply of_eq.mpr
  intro f
  rw [avg_prod]
  have e (u : U) :
      (Law.uniform V).avg (fun v : V => f (u.val+v.val)) =
        (Law.uniform V).avg (fun v : V => f v.val) :=
    translated (⟨u.val,h u.property⟩ : V) (fun v : V => f v.val)
  simp only [plus, e,avg_const]

theorem Prob.cost_mono (Y : Prob G) (h : U ≤ V) : Y.cost U ≤ Y.cost V := by
  have e := (Y+flat U).noise (flat V)
  rw [add_assoc,nested h] at e
  exact sub_le_sub e le_rfl

namespace Law
variable (μ : Law Ω) (X : Ω → G)
def region : Region (AddSubgroup G) := allGroups μ.p X (μ.ent X) μ.pos

theorem feasible_all (W : AddSubgroup G) : W ∈ (μ.region X).feasible := by
  simp [region,allGroups]

theorem greatest_iff : (μ.region X).Greatest A ↔ LargestBest μ X A := by
  simp [Region.Greatest,Region.Best,region,allGroups,LargestBest,BestGroup]

theorem score_step (h : V ≤ A) :
    (μ.region X).score V - (μ.region X).score U ≤
      2*(μ.region X).score A - (bits V-bits U) := by
  let R := ofVar μ X
  have hv := R.cost_mono h
  have ha := (μ.order_and_labels X A).2.2
  unfold R at hv
  rw [cost_eq,cost_eq] at hv
  rw [cost_eq] at ha
  change psi μ.p X (μ.ent X) V - psi μ.p X (μ.ent X) U ≤
    2*psi μ.p X (μ.ent X) A - _
  have hu := (ofVar μ X).cost_nonneg U
  rw [cost_eq] at hu
  simp only [objective_eq] at *
  linarith

def step (k : ℕ) (W : AddSubgroup G) : AddSubgroup G :=
  Classical.choose ((μ.region X).choose_trial (bounded W k) ⟨W,bounded_contains W k⟩)

theorem step_rule (k : ℕ) (W : AddSubgroup G) :
    (μ.region X).Chosen (bounded W k) (μ.step X k W) :=
  Classical.choose_spec ((μ.region X).choose_trial (bounded W k) ⟨W,bounded_contains W k⟩)

theorem step_between (hA : LargestBest μ X A) (hu : U ≤ A) (k : ℕ) :
    U ≤ μ.step X k U ∧ μ.step X k U ≤ A := by
  have pick := μ.step_rule X k U
  refine ⟨((mem_bounded _ _ _).mp pick.1).1, ?_⟩
  apply (μ.region X).stay ((μ.greatest_iff X).mpr hA) pick
    (fun w _ => μ.feasible_all X w)
  intro W hw
  obtain ⟨hle,hs⟩ := (mem_bounded _ _ _).mp hw
  refine ⟨W ⊓ A,(mem_bounded _ _ _).mpr ⟨le_inf hle hu,?_⟩,le_rfl⟩
  linarith [bits_mono (show W ⊓ A ≤ W from inf_le_left)]

theorem fixed_score (k : ℕ) (e : μ.step X k U = U)
    (hv : V ∈ bounded U k) (h : U < V) :
    (μ.region X).score U < (μ.region X).score V := by
  have pick := μ.step_rule X k U
  rw [e] at pick
  apply (pick.2.1 V hv).lt_of_ne
  intro he
  exact (not_lt_of_ge (pick.2.2 V hv he.symm)) ((μ.region X).strict h)

variable {P : ℕ} [NeZero P]

theorem step_adequate (hP : ∀ x : G, P • x = 0) (L : ℕ) (hL : P ≤ 2^L)
    (hA : LargestBest μ X A) (hu : U ≤ A) (t : ℕ) (ht : 0 < t)
    (big : 2*(μ.region X).score A ≤ t) :
    μ.step X (t+L) U = U ↔ U = A := by
  refine ⟨fun e => ?_,fun h => ?_⟩
  · by_contra hn
    obtain ⟨W,h₁,h₂,h₃,h₄⟩ := intermediate hP L hL t hu
    have hm := (mem_bounded U W (t+L)).mpr ⟨h₁,by push_cast; exact h₃⟩
    rcases h₄ with eq|large
    · subst W
      exact (not_lt_of_ge (show (μ.region X).score A ≤ (μ.region X).score U from hA.1 U))
        (μ.fixed_score X _ e hm (lt_of_le_of_ne hu hn))
    · have lt : U < W := h₁.lt_of_ne (by
        rintro rfl; linarith [(Nat.cast_pos (α:=ℝ)).mpr ht])
      linarith [μ.fixed_score X _ e hm lt,μ.score_step X (U := U) h₂]
  · subst U
    obtain ⟨h₁,h₂⟩ := μ.step_between X hA le_rfl (t+L)
    exact le_antisymm h₂ h₁

end Law
end QIso.Entropy
