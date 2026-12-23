import Quasigroup.MiddleLarge

/-! Close the no-restart, no-heavy-set branch using the uniform grid parameters. The conclusion names actual independent vectors, uniformly over all target prefixes. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
open Returns
variable (u : Band A W g d η) (v : At A W g s)
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  (prime : p ≤ 2^W) (small : Fintype.card Y ≤ 2^d)
  {J : Type w} (H : Finset J) (U : J → Finset Y) (old : H.card ≤ 2^(d*l))
  (xs : List X) (full : ∀ x, x ∈ xs)

include h u v prime small old full in
theorem board (room : l ≤ g) (none : restart A g s xs = .none)
    (pass : detect A W g s = .none) :
    Thinning.Images p d η (Thinning.Related H A U) := by
  have side := h.fit v.top (Fact.out : p.Prime).pos prime room h.inverse h.room
  have b := h.toWidth.return_budget A v.top ((size h.room le_rfl).trans u.1)
  obtain ⟨y,z⟩ := detect_none _ pass
  exact Summands.forced A _ v.pos b (regular A full none) z v.finish
    (h.cover_cost v.top) xs full H U side old small y

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem on_prefix {e : X ≃+ Y} (c : Thinning.Related H A U e) :
    Thinning.Related H (atLength A g j) (fun i => atLength (U i) g j) e := by
  obtain ⟨y,t,f⟩ := c
  exact ⟨y,t,length_change A _ f g j⟩

def targets (g : ℕ) (j : ℕ) (b : Bool) (z : J × Y) :=
  sample (U z.1) g (j,b,z.2)

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
theorem fresh {e : X ≃+ Y} (c : Thinning.Related H A U e) (z : Address X) :
    Thinning.Related (H ×ˢ univ) (sample A g z) (targets U g z.1 z.2.1) e := by
  obtain ⟨y,t,f⟩ := c
  exact ⟨(y,e z.2.2),mem_product.mpr ⟨t,mem_univ _⟩,sample_move A e f _ z⟩

include old small in
omit [Fact p.Prime] [Module (ZMod p) Y] [DecidableEq Y] [AddCommGroup Y] in
theorem cost_name : (H ×ˢ (univ : Finset Y)).card ≤ 2^(d*(l+1)) := by
  rw [card_product,card_univ,Nat.mul_succ,pow_add]
  exact Nat.mul_le_mul old small

end QIso.Middle

