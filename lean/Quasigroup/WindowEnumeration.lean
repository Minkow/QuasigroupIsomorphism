import Quasigroup.WindowMaterialize

/-!
# Exact enumeration rule for the local search

The two tests on a generated table are membership in the short ball
and an integer order comparison. They enumerate precisely the abstract
trials used in the convergence proof.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {X : Ω → G} {r p : ℕ} {C D : Set G}

theorem length.index (hc : W.length r C) (hd : W.length r D) (k : ℕ) :
    orderBits D - orderBits C ≤ (k:ℝ) ↔ D.ncard ≤ 2^k*C.ncard := by
  have hu := Nat.cast_pos (α := ℝ) |>.mpr hc.order_pos
  have hw := Nat.cast_pos (α := ℝ) |>.mpr hd.order_pos
  rw [orderBits,orderBits,← Real.logb_div hw.ne' hu.ne',
    Real.logb_le_iff_le_rpow (by norm_num) (div_pos hw hu),Real.rpow_natCast,div_le_iff₀ hu]
  exact_mod_cast Iff.rfl

namespace Space
variable (S : W.Space V r) [Finite V] [NeZero p] (hP : ∀ x : G, p • x = 0)
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius)

theorem feasible : W.length r S.code := ⟨V,_,inferInstance,S,rfl⟩

include hx room
theorem recovers (v : Fin r → Ω × Ω) (gen : W.Hull r S.code (W.points X v) D) :
    S.expand hP X v = D := by
  have h := S.expand_le hP hx room v gen.ok gen.base gen.contains
  have hl := (S.length_expand hP hx room v).recover (by omega) (by omega)
    (h.trans gen.ok.short)
  exact Set.Subset.antisymm h
    (gen.least _ hl (S.base_expand _ _ _) (S.points_expand hP hx room v))

theorem expand_trial (v : Fin r → Ω × Ω)
    (short : S.expand hP X v ⊆ W.shortValues r)
    (size : (S.expand hP X v).ncard ≤ 2^r*S.code.ncard) :
    W.Trial X r S.code (S.expand hP X v) := by
  have hl := (S.length_expand hP hx room v).recover (by omega) (by omega) short
  refine ⟨⟨hl,S.base_expand _ _ _,Set.inter_subset_right,?_⟩,(S.feasible.index hl r).mpr size⟩
  intro E he base sub
  apply S.expand_le hP hx room v he base
  intro z hz
  refine sub ⟨?_,S.points_expand hP hx room v hz⟩
  obtain ⟨i,rfl⟩ := hz
  exact ⟨v i,rfl⟩

variable [Fintype Ω] [Fintype G]

def enumerate (S : W.Space V r) (hP : ∀ x : G, p • x = 0) (X : Ω → G) :=
  (univ.image (S.expand hP X)).filter fun D =>
    D ⊆ W.shortValues r ∧ D.ncard ≤ 2^r*S.code.ncard

theorem exact_trials [Nonempty Ω] (hP : ∀ x : G, p • x = 0) :
    S.enumerate hP X = W.options X r S.code := by
  ext D
  rw [enumerate,mem_filter,option_iff]
  constructor
  · rintro ⟨h,short,size⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact S.expand_trial hP hx room v short size
  · intro h
    obtain ⟨v,gen⟩ := h.hull.generate S.feasible (by omega) r h.limit
    exact ⟨mem_image.mpr ⟨v,mem_univ _,S.recovers hP hx room v gen⟩,h.hull.ok.short,
      (S.feasible.index h.hull.ok r).mp h.limit⟩
end Space

omit [AddCommGroup V] in
/-- Counts before removing repeats. -/
theorem entries [Fintype Ω] [Finite V] [NeZero p] :
    Nat.card ((Fin r → Ω × Ω) × V × (Fin r → ZMod p)) =
      (Fintype.card Ω * Fintype.card Ω)^r * (Nat.card V * p^r) := by
  letI := Fintype.ofFinite V
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]

end QIso.Entropy.Window
