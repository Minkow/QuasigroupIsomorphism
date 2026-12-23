import Quasigroup.WindowRunData

/-! For a feasible code the fibre counts are exact partition block sizes. The executable comparison uses integer cross products and orders tied scores by decreasing cardinality. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m

variable (hx : W.Fits X 1) (cap : 2+r ≤ W.radius) (hr : 2*r ≤ W.radius)
include hx cap hr

omit [Nonempty Ω] in
theorem mass (hc : W.length r ↑C) (a : Ω) :
    T.fibre C a = Entropy.block (W.partition X ↑C) a := by
  ext b
  rw [Input.fibre,Entropy.block,mem_filter,mem_filter,m.labels]
  exact and_congr_right' (hc.rel hx cap hr a b).symm

omit [Nonempty Ω] in
theorem score_denominator (hc : W.length r ↑C) :
    T.denominator C = denom (W.partition X ↑C) := by
  unfold Input.denominator denom Entropy.count
  exact prod_congr rfl fun a _ => by rw [m.mass hx cap hr hc]

theorem leq (hc : W.length r ↑C) (hd : W.length r ↑D) :
    T.leq C D = true ↔ W.price X ↑C ≤ W.price X ↑D := by
  rw [Input.leq,decide_eq_true_eq,m.score_denominator hx cap hr hc,
    m.score_denominator hx cap hr hd,Window.compare X hc hd,
    Set.ncard_coe_finset,Set.ncard_coe_finset]

theorem prefer (hc : W.length r ↑C) (hd : W.length r ↑D) :
    T.prefer C D = true ↔
    W.price X ↑C ≤ W.price X ↑D ∧ (W.price X ↑D = W.price X ↑C → D.card ≤ C.card) := by
  have a := m.leq hx cap hr hc hd
  have b := m.leq hx cap hr hd hc
  simp only [Input.prefer,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,a]
  rw [← Bool.not_eq_true,b]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨v,fun e => h.resolve_left (not_not.mpr e.le)⟩
  rintro ⟨v,h⟩
  exact ⟨v,or_iff_not_imp_left.mpr (fun k => h (le_antisymm (not_not.mp k) v))⟩

end Models

end QIso.WindowRun

