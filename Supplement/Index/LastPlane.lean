import Supplement.Index.Isometries
import Supplement.Recognition.LinearCount
import Quasigroup.WittRecover

/-!
# A sharper count at a final hyperbolic plane

On the perpendicular complement of the fixed subspace the image
of a nonzero vector is nonzero. Taking the last two directions in
one hyperbolic plane replaces the last factor eight by six over
the binary field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Submodule Isometry Sesqui Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] {O : Model K V}

omit [Finite K] in
theorem nonzero_image (B : Form K V) (U : Submodule K V) {v : V}
    (p : v ∈ perp B U) (n : v ≠ 0) :
    Nat.card (fixes B U) ≤ (Nat.card (perp B U) - 1) * Nat.card (fixes B (U ⊔ K ∙ v)) := by
  have h (a : fixes B U) : a.val v ∈ perp B U := by
    intro x m
    have l := a.property.1 v x
    rwa [a.property.2 x m,p x m] at l
  let f (a : fixes B U) : {x : perp B U // x ≠ 0} :=
    ⟨⟨a.val v,h a⟩,fun e => n (a.val.injective ((congrArg Subtype.val e).trans
        (map_zero a.val).symm))⟩
  rw [← Recognition.punctured]
  exact using_image B U v f (fun _ _ e => congrArg (fun z => z.val.val) e)

theorem last_plane (P : Pair O) (q : Nat.card K = 2) :
    Nat.card (fixes O.B P.part.rest) ≤ 6 := by
  let W := P.part.rest
  let U := W ⊔ K ∙ P.u
  have p : P.u ∈ perp O.B W := by
    intro x m
    have e := (P.part.orth x).mp m (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) x = 0 at e
    rwa [one_smul,zero_smul,add_zero] at e
  have n : P.u ∉ W := by
    intro m
    have e := (P.part.orth P.u).mp m (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) P.u = 0 at e
    rw [zero_smul,one_smul,zero_add,P.vu] at e
    exact one_ne_zero e
  have a := nonzero_image O.B W p (fun e => n (e ▸ W.zero_mem))
  have d : finrank K (perp O.B W) = 2 := by
    have t : finrank K V = 2 + finrank K W := P.rank
    have b := codimension O.B W
    omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := perp O.B W),q,d] at a
  have r : W < U := lt_of_le_not_ge le_sup_left (fun h =>
    n (h (Submodule.mem_sup_right (mem_span_singleton_self _))))
  have u : finrank K (perp O.B U) ≤ 1 := by
    letI : FiniteDimensional K V := Module.Finite.of_finite
    have l := Submodule.finrank_lt_finrank_of_lt r
    have b := codimension O.B W
    have c := codimension O.B U
    omega
  have b := (triangular O.B U).trans (Nat.pow_le_pow_right Nat.card_pos
    (Nat.mul_le_mul u (Nat.succ_le_succ u)))
  rw [q] at b
  have f : Nat.card (fixes O.B U) ≤ 2 := by
    by_contra! t
    exact (Nat.pow_lt_pow_left t (by decide : 2 ≠ 0)).not_ge b
  exact a.trans (Nat.mul_le_mul_left 3 f)

theorem ten_form_order (P : Pair O) (q : Nat.card K = 2) (d : finrank K V = 10) :
    Nat.card O.B.iso ≤ 3 * 2^53 := by
  have s : finrank K (perp O.B P.part.rest) = 2 := by
    have := P.rank
    have := codimension O.B P.part.rest
    omega
  have a := triangular_until O.B P.part.rest 16 9 (by
    rw [s,q]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (last_plane P q) 2)) ⊥ bot_le
  have b := codimension O.B ⊥
  rw [finrank_bot,zero_add,d] at b
  rw [fixes_bot,b,q] at a
  by_contra! h
  have c := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    (by decide : 0 < 16)
  exact c.not_ge a

end QIso.Supplement.Index
