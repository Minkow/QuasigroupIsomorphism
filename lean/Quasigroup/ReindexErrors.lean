import Quasigroup.ReindexFibres

/-! The predicted colors and the exact set of errors are transported by every true change of variables. Source and target may use different spanning lists and dictionary orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}
variable {E} {Γ : Set (Pair n G)} {Δ : Set (Pair n H)} {k : ℕ}
variable {C : Type w} [Fintype C] {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y) (g : H → Y)
  (eq : ∀ x, g (E x) = f x)

def wrong (L : List Y) (a : Fin k → Option Γ) (x : G) :=
  Predictor.read (values a) e f L (values a x) ≠ f x

omit [NeZero n] in
include eq in
theorem errors (w : Matched E Γ Δ)
    (L T : List Y) (l : ∀ x, x ∈ L) (t : ∀ x, x ∈ T)
    (a : Fin k → Option Γ) (p : span a = AddSubgroup.closure Γ)
    {j : ℕ} (b : Fin j → Option Δ) (q : span b = AddSubgroup.closure Δ) (x : G) :
    wrong e f L a x ↔ wrong e g T b (E x) := by
  rw [wrong,wrong,read_eq _ _ _ _ _ l,read_eq _ _ _ _ _ t,eq,
    dict E _ _ (w.same_keys a p b q) e f g eq]

variable [Module (ZMod n) G] [Module (ZMod n) H]
  (a : Aligned E M N) (O : Origin n M) (P : Origin n N) (b : ℕ)

include a eq in
theorem matched : Matched E (pool (indicators e f) O b : Set (Pair n G))
    (pool (indicators e g) P b : Set (Pair n H)) :=
  survives a _ _ (fun c x => by simp only [indicators,eq]) O P b

include a eq in
theorem consistent :
    safe O e f b ↔ safe P e g b := by
  rw [safe,safe,a.amount]
  exact (matched e f g eq a O P b).clean_iff

include eq in
theorem directions (x : G) (ξ : Dual H) :
    pull E ξ ∈ Score.directions n (indicators e f) b x ↔
      ξ ∈ Score.directions n (indicators e g) b (E x) :=
  direction _ _ (fun c x => by simp only [indicators,eq]) _ _ _

end QIso.Fourier.Reindex

