import Supplement.FullDegree.Levels
import Supplement.ClassicalParameters

/-!
# The binary field and the missing level inside a perpendicular space

The polar form is alternating over the binary field. If the
perpendicular space has more than half the ambient dimension,
it contains a representative of each required quadratic value.
Adding the fixed totally singular subspace preserves that value.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

theorem binary_one (q : Nat.card K = 2) {c : K} (h : c ≠ 0) : c = 1 :=
  ((Nat.card_eq_two_iff' (0 : K)).mp q).unique h one_ne_zero

theorem binary_self (O : Model K V) (q : Nat.card K = 2) (x : V) : O.B x x = 0 := by
  cases m : O.marked with
  | true =>
    have h : -(1:K) = 1 := binary_one q (neg_ne_zero.mpr one_ne_zero)
    rw [O.self m,two_mul,←one_mul (O.q x)]
    nth_rw 1 [←h]
    rw [neg_mul,neg_add_cancel]
  | false =>
    obtain ⟨t,h⟩ := (O.plain m).2 x
    have e : O.s.star t = t := by
      by_cases z : t = 0
      · rw [z,map_zero]
      have n : O.s.star t ≠ 0 := fun b => z (by
        rw [←O.s.star_star t,b,map_zero])
      exact (binary_one q n).trans (binary_one q z).symm
    rwa [e,add_sub_cancel_right] at h

theorem binary_even [Finite V] (O : Model K V) (q : Nat.card K = 2) :
    Even (finrank K V) := alternating_even O.B (binary_self O q)

variable [Finite K] [Finite V] {U : Submodule K V}

theorem meet (O : Model K V) (q : Nat.card K = 2) (d : 2 * finrank K U < finrank K V)
    (x : V) : ∃ v ∈ perp O.B U, O.q v = O.q x := by
  by_cases z : O.q x = 0
  · exact ⟨0,Submodule.zero_mem _,(q_origin O).trans z.symm⟩
  have h : O.marked = true := by
    cases m : O.marked
    · exact False.elim (z (by rw [(O.plain m).1]; rfl))
    rfl
  by_contra! a
  have k (v : V) (m : v ∈ perp O.B U) : O.q v = 0 := by
    by_contra n
    exact a v m ((binary_one q n).trans (binary_one q z).symm)
  have t : Totally O (perp O.B U) := by
    refine ⟨?_,k⟩
    intro v m w n
    have l := k _ (Submodule.add_mem _ m n)
    rwa [(O.extra h).2.2,k v m,k w n,zero_add,zero_add] at l
  have l := t.small
  have b := codimension O.B U
  omega

abbrev Shell (O : Model K V) (x : V) := {y : V // O.B y y = O.B x x ∧ O.q y = O.q x}

theorem binary_shell (x : V) (q : Nat.card K = 2) (d : finrank K V = 8)
    (s : Totally O U) (r : finrank K U = 3) :
    120 ≤ Nat.card (Shell O x) := by
  let Y : Set V := {y | y ∉ perp O.B U ∧ O.B y y = O.B x x ∧ O.q y = O.q x}
  have h : Nat.card V ≤ Nat.card (perp O.B U) + Nat.card Y * Nat.card K := by
    rw [← Nat.card_congr (Submodule.topEquiv (R := K) (M := V)).toEquiv]
    exact slice s x le_top Y (fun _ _ n b e => ⟨n,b,e⟩)
  obtain ⟨v,m,a⟩ := meet O q (U := U) (by omega) x
  have e (u : U) : O.q (v + u.val) = O.q x := by
    cases t : O.marked
    · rw [(O.plain t).1]; rfl
    rw [(O.extra t).2.2,m _ u.property,a,s.2 _ u.property,add_zero,add_zero]
  have inside (u : U) : v+u.val ∈ perp O.B U :=
    Submodule.add_mem _ m (s.1 _ u.property)
  let f : Y ⊕ U → Shell O x := Sum.elim (fun y => ⟨y.val,y.property.2⟩)
    (fun u => ⟨v+u.val,(binary_self O q _).trans (binary_self O q _).symm,e u⟩)
  have inj : Function.Injective f := by
    rintro (y|u) (z|w) t
    · have h : y.val = z.val := congrArg (fun z : Shell O x => z.val) t
      exact congrArg Sum.inl (Subtype.ext h)
    · have h : y.val = v+w.val := congrArg Subtype.val t
      exact False.elim (y.property.1 (h.symm ▸ inside w))
    · have h : v+u.val = z.val := congrArg Subtype.val t
      exact False.elim (z.property.1 (h ▸ inside u))
    have h : v+u.val = v+w.val := congrArg Subtype.val t
    exact congrArg Sum.inr (Subtype.ext (add_left_cancel h))
  have b := Nat.card_le_card_of_injective f inj
  have p : finrank K (perp O.B U) = 5 := by
    have := codimension O.B U
    omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    Module.natCard_eq_pow_finrank (K := K) (V := perp O.B U),q,d,p] at h
  rw [Nat.card_sum,Module.natCard_eq_pow_finrank (K := K) (V := U),q,r] at b
  omega

theorem lower (O : Model K V) (d : 7 ≤ finrank K V) (x : V) :
    15 * Nat.card K ^ (finrank K V - 1) ≤ 16 * Nat.card (Shell O x) := by
  have w (U : Submodule K V) (s : Totally O U) (u : 16 ≤ Nat.card K ^ finrank K U) :
      15 * Nat.card K ^ (finrank K V - 1) ≤ 16 * Nat.card (Shell O x) := by
    let f : Level O x → Shell O x := fun y => ⟨y.val,y.property.2⟩
    have i : Function.Injective f := by
      intro y z h
      have e : y.val = z.val := congrArg (fun z : Shell O x => z.val) h
      exact Subtype.ext e
    exact (wide s u (by omega) x).trans (Nat.mul_le_mul_left _
      (Nat.card_le_card_of_injective f i))
  by_cases b : 9 ≤ finrank K V
  · obtain ⟨U,r,t,p⟩ := room O 4 (by omega)
    exact w U ⟨t,p⟩ ((show 16 ≤ 2^4 by decide).trans
      ((Nat.pow_le_pow_left Finite.one_lt_card 4).trans (Nat.pow_le_pow_right Nat.card_pos r)))
  obtain ⟨U,r,t,p⟩ := room O 3 (by omega)
  by_cases c : 4 ≤ finrank K U
  · exact w U ⟨t,p⟩ ((show 16 ≤ 2^4 by decide).trans
      ((Nat.pow_le_pow_left Finite.one_lt_card 4).trans (Nat.pow_le_pow_right Nat.card_pos c)))
  have q : 2 ≤ Nat.card K := Finite.one_lt_card
  rcases q.eq_or_lt with a|a
  · obtain ⟨k,h⟩ := binary_even O a.symm
    have e : finrank K V = 8 := by omega
    rw [←a,e]
    exact Nat.mul_le_mul_left 16 (binary_shell x a.symm e (U := U) ⟨t,p⟩ (by omega))
  exact w U ⟨t,p⟩ ((show 16 ≤ 3^3 by decide).trans
    ((Nat.pow_le_pow_left a 3).trans (Nat.pow_le_pow_right Nat.card_pos r)))

end QIso.Supplement.FullDegree
