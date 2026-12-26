import Supplement.FullDegree.Room

/-!
# A lower bound for every nonzero level orbit

Choose a singular direction from the restriction of the pairing
to a fixed totally singular subspace. Translation along this direction
corrects the norm and preserves the restriction. One field element
then suffices to recover the original vector.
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

abbrev Level (O : Model K V) (x : V) :=
  { y : V // y ≠ 0 ∧ O.B y y = O.B x x ∧ O.q y = O.q x }

theorem adjust {u v : V} (a : Singular O u) (e : O.B v u = 1) (x : V) :
    ∃ c : K, O.B (v+c•u) (v+c•u) = O.B x x ∧ O.q (v+c•u) = O.q x := by
  cases t : O.marked with
  | true =>
    refine ⟨O.q x - O.q v,?_⟩
    rw [O.self t,O.self t,(O.extra t).2.2,(O.extra t).2.1,a.2,O.B.scale,e]
    constructor <;> ring
  | false =>
    obtain ⟨q,h⟩ := O.plain t
    obtain ⟨r,hr⟩ := h v
    obtain ⟨s,hs⟩ := h x
    refine ⟨r-s,?_,by rw [q]; rfl⟩
    rw [O.B.add_left,O.B.add,O.B.add ((r-s)•u),O.B.scale,e,mul_one,
      O.swap v ((r-s)•u),O.B.scale,e,mul_one,O.B.scale,O.B.scale_left,a.1,mul_zero,
      mul_zero,add_zero,map_sub]
    linear_combination hr - hs

variable {U : Submodule K V}

def read (O : Model K V) (U : Submodule K V) (v : V) : Dual K U :=
  (O.B.right v).comp U.subtype

def pivot (f : Dual K U) : U :=
  if h : ∃ u, f u = 1 then h.choose else 0

theorem unit {v : V} (h : v ∉ perp O.B U) : O.B v (pivot (read O U v)).val = 1 := by
  have s : ∃ z ∈ U, O.B v z ≠ 0 := by
    by_contra! k
    exact h k
  obtain ⟨z,m,n⟩ := s
  have e : ∃ u, read O U v u = 1 := by
    refine ⟨⟨(O.B v z)⁻¹ • z,U.smul_mem _ m⟩,?_⟩
    change O.B v ((O.B v z)⁻¹ • z) = 1
    rw [O.B.scale,inv_mul_cancel₀ n]
  change read O U v _ = _
  rw [pivot,dif_pos e]
  exact e.choose_spec

theorem slice [Finite V] [Finite K] (s : Totally O U) (x : V)
    {A : Submodule K V} (inside : U ≤ A) (Y : Set V)
    (accept : ∀ y ∈ A, y ∉ perp O.B U → O.B y y = O.B x x → O.q y = O.q x → y ∈ Y) :
    Nat.card A ≤ Nat.card (perp O.B U) + Nat.card Y * Nat.card K := by
  let recov (y : Y × K) : V := y.1.val - y.2 • (pivot (read O U y.1.val)).val
  let g : perp O.B U ⊕ (Y × K) → V := Sum.elim Subtype.val recov
  have sur : (A : Set V) ⊆ Set.range g := by
    intro v hv
    by_cases h : v ∈ perp O.B U
    · exact ⟨Sum.inl ⟨v,h⟩,rfl⟩
    let u := pivot (read O U v)
    have e : O.B v u.val = 1 := unit h
    obtain ⟨c,b,q⟩ := adjust (s.singular u.property) e x
    have same : read O U (v+c•u.val) = read O U v := by
      apply LinearMap.ext
      intro z
      change O.B (v+c•u.val) z.val = O.B v z.val
      rw [O.B.add_left,O.B.scale_left,s.1 _ u.property _ z.property,mul_zero,add_zero]
    have out : v+c•u.val ∉ perp O.B U := by
      intro n
      have m : O.B (v+c•u.val) u.val = O.B v u.val := DFunLike.congr_fun same u
      rw [n _ u.property,e] at m
      exact zero_ne_one m
    have mem := accept _ (A.add_mem hv (A.smul_mem c (inside u.property))) out b q
    refine ⟨Sum.inr (⟨_,mem⟩,c),?_⟩
    change v+c•u.val - c • (pivot (read O U (v+c•u.val))).val = v
    rw [same]
    exact add_sub_cancel_right _ _
  have a := Nat.card_le_card_of_injective _ (Set.inclusion_injective sur)
  have b := Nat.card_le_card_of_surjective (Set.rangeFactorization g)
    Set.rangeFactorization_surjective
  simpa only [Nat.card_sum,Nat.card_prod] using a.trans b

theorem cover [Finite V] [Finite K] (s : Totally O U) (x : V) :
    Nat.card V ≤ Nat.card (perp O.B U) + Nat.card (Level O x) * Nat.card K := by
  rw [← Nat.card_congr (Submodule.topEquiv (R := K) (M := V)).toEquiv]
  exact slice s x le_top {y | y ≠ 0 ∧ O.B y y = O.B x x ∧ O.q y = O.q x}
    (fun _ _ n b q => ⟨fun e => n (e ▸ Submodule.zero_mem _),b,q⟩)

theorem lower [Finite V] [Finite K] (O : Model K V) (d : 9 ≤ finrank K V) (x : V) :
    15 * Nat.card K ^ (finrank K V - 1) ≤ 16 * Nat.card (Level O x) := by
  obtain ⟨U,r,t,q⟩ := room O 4 (by omega)
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have h := cover (O := O) (U := U) ⟨t,q⟩ x
  have e := codimension O.B U
  have m : 16 * Nat.card (perp O.B U) ≤ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := perp O.B U),
      Module.natCard_eq_pow_finrank (K := K) (V := V),← e,pow_add]
    have b : 16 ≤ Nat.card K ^ finrank K U := (show 16 ≤ 2^4 by decide).trans
      ((Nat.pow_le_pow_left Finite.one_lt_card 4).trans (Nat.pow_le_pow_right Nat.card_pos r))
    exact Nat.mul_le_mul_right _ b
  have b : 15 * Nat.card V ≤ 16 * (Nat.card (Level O x) * Nat.card K) := by omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
    show finrank K V = finrank K V - 1 + 1 by omega,pow_succ,←mul_assoc,←mul_assoc] at b
  exact Nat.le_of_mul_le_mul_right b Nat.card_pos

end QIso.Supplement.FullDegree
