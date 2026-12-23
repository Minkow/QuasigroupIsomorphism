import Supplement.AutomorphismCounts

/-!
# Counting the loss on passing to a centralizer

The first kernel centralizes the projective action. The second kernel
centralizes every matrix. Distinct cosets between these kernels determine
distinct characters, even when the characteristic divides the group order.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Separation
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F}
  {S : Subgroup F} {Y : Subgroup P}

def cut (Y N : Subgroup P) := Y ⊓ centralizer (N : Set P)

def above (Y : Subgroup P) (f : P →* F) (S : Subgroup F) :=
  Y ⊓ (centralizer (S : Set F)).comap f

theorem aut_cost [Finite V] [Finite F] (n : S.Normal) (Y : Subgroup P) (f : P →* F) :
    Nat.card Y ≤ Nat.card (MulAut S) * Nat.card (above Y f S) := by
  let θ := MulAut.conjNormal (H := S)
  apply Index.label_count _ Y.subtype Y.subtype_injective (fun x => θ (f x.val))
  intro x y e
  refine ⟨Y.mul_mem (Y.inv_mem y.property) x.property,mem_comap.mpr ?_⟩
  have h : θ (f (y.val⁻¹ * x.val)) = 1 := by rw [map_mul,map_inv,map_mul,map_inv,e,inv_mul_cancel]
  apply mem_centralizer_iff.mpr
  intro s hs
  have r := congrArg Subtype.val (DFunLike.congr_fun h ⟨s,hs⟩)
  exact (mul_inv_eq_iff_eq_mul.mp r).symm

theorem above_central (t : above Y f S) : ∀ s ∈ S, f t.val * s = s * f t.val :=
  fun s hs => (mem_centralizer_iff.mp t.property.2 s hs).symm

theorem same_ratio {a b x : P} {c : K}
    (ea : ∀ v, a.val (x.val v) = c • x.val (a.val v))
    (eb : ∀ v, b.val (x.val v) = c • x.val (b.val v)) :
    x * (b⁻¹ * a) = b⁻¹ * a * x := by
  apply mul_left_cancel (a := b)
  rw [←mul_assoc b (b⁻¹ * a),mul_inv_cancel_left]
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  have e : b.val ((b⁻¹ * a).val v) = a.val v :=
    DFunLike.congr_fun (congrArg Subtype.val (mul_inv_cancel_left b a)) v
  change b.val (x.val ((b⁻¹ * a).val v)) = a.val (x.val v)
  rw [eb,ea,e]

namespace Projection
variable (B : Projection A f) [Nontrivial V]
include B

theorem perfect_cut [Finite V] [Finite F] (n : S.Normal)
    (sub : S.comap f ≤ A.H) (le : Y ≤ A.H) (pf : Perfect (⊤ : Subgroup S)) :
    Nat.card Y ≤ Nat.card (MulAut S) * Nat.card (cut Y (S.comap f)) := by
  apply (aut_cost n Y f).trans
  apply Nat.mul_le_mul_left
  apply card_le_of_le
  intro y h
  have e := B.lift_commute sub (le h.1) pf (above_central (⟨y,h⟩ : above Y f S))
  exact ⟨h.1,mem_centralizer_iff.mpr fun x hx => (e x hx).symm⟩

theorem character_cut [Finite V] [Finite K] [Finite F] (sub : S.comap f ≤ A.H)
    (le : Y ≤ A.H) :
    Nat.card (above Y f S) ≤ Nat.card S * Nat.card (cut Y (S.comap f)) := by
  letI := Index.finite_chars S K
  choose χ hχ using fun t : above Y f S =>
    B.character sub (le t.property.1) (above_central t)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Index.characters S K))
  apply Index.label_count _ _ (above Y f S).subtype_injective χ
  intro a b h
  refine ⟨Y.mul_mem (Y.inv_mem b.property.1) a.property.1,mem_centralizer_iff.mpr ?_⟩
  intro x hx
  exact same_ratio (hχ a ⟨x,hx⟩) (h.symm ▸ hχ b ⟨x,hx⟩)

theorem log_cut [Finite V] [Finite K] [Finite F] (n : S.Normal)
    (sub : S.comap f ≤ A.H) (le : Y ≤ A.H) :
    Nat.card Y ≤ Nat.card S ^ (Nat.log 2 (Nat.card S) + 1) *
      Nat.card (cut Y (S.comap f)) := by
  rw [pow_succ,mul_assoc]
  exact (aut_cost n Y f).trans (Nat.mul_le_mul (Index.aut_log S) (B.character_cut sub le))

end Projection
end QIso.Supplement.Matrix.Frame
