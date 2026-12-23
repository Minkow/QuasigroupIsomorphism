import Quasigroup.SignedAmbient

/-! Reservoir indices 0,1,2 and 3,4,5 supply the two filters. The
whole product acts on the section without separate half-space projections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

variable (P : Fin 6 ↪ I)
  (R : Section G (V I K ⊗[ZMod p] V I K) M)

omit [Module (ZMod p) K] in
theorem window {g : G} (e : acts (V I K) g = step s d i j x) :
    win (V I K) (V I K) g = (jump s d i j x,jump s d i j x) := by
  change (acts (V I K) g - 1, acts (V I K) g - 1) = _
  rw [e]
  rfl

theorem pair_pass (h : Levi s I G) (d e : Side) :
    Pass R (cross p (unit d (P 2) d (P 0),unit d (P 2) d (P 0))
      (unit e (P 5) e (P 3),unit e (P 5) e (P 3))) := by
  obtain ⟨u,hu⟩ := h d (P 2) (P 1) (P.injective.ne (by decide)) 1
  obtain ⟨v,hv⟩ := h e (P 5) (P 4) (P.injective.ne (by decide)) 1
  obtain ⟨w,hw⟩ := h d (P 1) (P 0) (P.injective.ne (by decide)) 1
  obtain ⟨t,ht⟩ := h e (P 4) (P 3) (P.injective.ne (by decide)) 1
  have clear (a b c l : Fin 6) (ac : a ≠ c) (al : a ≠ l) (bc : b ≠ c) (bl : b ≠ l) :
      jump s d (P a) (P b) 1 * jump s e (P c) (P l) 1 = 0 :=
    jump_zero _ _ _ (P.injective.ne ac) (P.injective.ne al) (P.injective.ne bc)
      (P.injective.ne bl) _ _
  have pass := Pass.pair R (a := u) (b := v) (c := w) (d := t)
  rw [window hu,window hv,window hw,window ht] at pass
  have eq₁ := clear 2 1 5 4 (by decide) (by decide) (by decide) (by decide)
  have eq₂ := clear 1 0 4 3 (by decide) (by decide) (by decide) (by decide)
  have eq₃ := clear 2 1 4 3 (by decide) (by decide) (by decide) (by decide)
  have r := pass (Prod.ext eq₁ eq₁) (Prod.ext eq₂ eq₂) (Prod.ext eq₃ eq₃)
  have a := consecutive s d (i := P 2) (j := P 1) (k := P 0) (P.injective.ne (by decide))
    (P.injective.ne (by decide)) (P.injective.ne (by decide))
  have b := consecutive s e (i := P 5) (j := P 4) (k := P 3) (P.injective.ne (by decide))
    (P.injective.ne (by decide)) (P.injective.ne (by decide))
  rw [←a,←b]
  exact r


end QIso.Signed
