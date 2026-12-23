import Quasigroup.Fibres

/-! From a covered spectrum and a bounded number of induced patterns
to a single explicit deterministic colouring rule. -/
namespace QIso.Fourier
open Finset
noncomputable section

variable {G I A J : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup A] [Fintype A]
  [DecidableEq A] [Fintype J]

/-- Here A is the value space of the retained quadratic coordinates.
Only the stated rank, cutoff, predictor and array hypotheses are external. -/
theorem colour_error (I : Type*) [Fintype I] [DecidableEq I]
    (π : G → A) (u : G → Bool) (B : J → Form G) (bad : G → Prop)
    (q : Dual A → Phase G) (r ρ ε : ℝ)
    (hsub : ∀ L ∈ Set.range B, ∀ T ∈ Set.range B, L - T ∈ Set.range B)
    (htrans : ∀ j, transpose (B j) ∈ Set.range B)
    (hrank : ∀ L ∈ Set.range B, L ≠ 0 → density (fun h => L h = 0) ≤ r^2)
    (hr : 0 ≤ r) (hρ : Fintype.card A * r ≤ ρ) (h4 : r^2 ≤ (4*ρ^2)^4)
    (hgraph : ∀ h, ¬ bad h → ∀ ξ, (∀ j, B j h ≠ ξ) → ‖hat (diff (liftR (bit u)) h) ξ‖ ≤ ρ)
    (heval : ∀ χ x, (q χ).q x = χ (π x))
    (hq : ∀ i, (q i).B ∈ Set.range B) (hi : Function.Injective fun i => (q i).B)
    (hcut : ∀ t : Phase G, t.B ∈ Set.range B → (∀ i, (q i).q ≠ t.q) →
      ‖mean (t.remove (liftR (bit u)))‖ ≤ ρ)
    (hn : (univ.image (pattern (I := I) u)).card < 2 ^ (Fintype.card I ^ 3))
    (hε : 0 ≤ ε)
    (hsize : density bad + ((1 + 3 * Fintype.card A) * ρ)^2 + Fintype.card J * (4 * ρ^2) ≤ ε^8) :
    (mean (fun x => if majority π u x ≠ u x then (1:ℝ) else 0)) ^ (Fintype.card I ^ 3) ≤
      (Fintype.card I : ℝ)^3 * ε := by
  rw [majority_loss]
  have hp := project_range π (bit_range u)
  refine few_arrays I u hn hp hε ?_
  let c := hat (liftR (value π (bit u)))
  have he := predictor_eq π q heval (bit u)
  have h₁ : ∀ i, ‖c i‖ ≤ 1 := (small_lift (value_range π (bit_range u))).hat_bound
  have hd : Fintype.card (Dual A) = Fintype.card A := AddChar.card_eq
  have h₂ : ∀ i, mean ((q i).remove (liftR (bit u) - predict q c)) = 0 := by
    unfold c
    rw [he]
    exact project_orth π q heval _
  have h₃ : Small (liftR (bit u) - predict q c) := by
    unfold c
    rw [he]
    exact small_sub (bit_range u) hp
  have v := prediction B bad (liftR (bit u)) q c r ρ hsub htrans hrank hr
    (by rw [hd]; exact hρ) h4 hgraph hq hi hcut h₁ h₂ h₃
  unfold c at v
  rw [hd, he] at v
  have ho : liftR (bit u - project π (bit u)) = liftR (bit u) - liftR (project π (bit u)) := by
    funext x
    simp [liftR]
  rw [ho]
  exact v.trans hsize

end
end QIso.Fourier
