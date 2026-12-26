import Supplement.Recognition.Frames

/-!
# Coordinates relative to a hyperbolic pair

The affine chart normalizes the pairing with u to one. The coefficient
of u is read by pairing with v. No division by two is involved.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def chart (P : Pair O) (z : V) (a : K) := z + (P.v + a • P.u)

theorem chart_unit (P : Pair O) {z : V} (h : O.B z P.u = 0) (a : K) :
    O.B (chart P z a) P.u = 1 := by
  rw [chart,O.B.add_left,h,zero_add,O.B.add_left,P.vu,O.B.scale_left,P.uu,mul_zero,add_zero]

theorem chart_coeff (P : Pair O) {z : V} (h : O.B z P.v = 0) (a : K) :
    O.B P.v (chart P z a) = a := by
  rw [chart,O.B.add,O.B.flip_zero h,zero_add,O.B.add,P.vv,O.B.scale,P.vu,zero_add,mul_one]

theorem chart_unique (P : Pair O) {z w : V} {a b : K}
    (h : O.B z P.v = 0) (k : O.B w P.v = 0)
    (e : chart P z a = chart P w b) : z = w ∧ a = b := by
  have t : a = b := by rw [←chart_coeff P h a,e,chart_coeff P k]
  subst b
  exact ⟨add_right_cancel e,rfl⟩

theorem chart_exists (P : Pair O) {z : V} (h : O.B z P.u = 0) (k : O.B z P.v = 0) :
    ∃ a : K, Singular O (chart P z a) := by
  obtain ⟨a,b,q⟩ := correct_norm O P z (O.B.flip_zero h) (O.B.flip_zero k) 0
  exact ⟨a,b.trans (origin O).1,q.trans (origin O).2⟩

theorem chart_extends (P : Pair O) {U : Submodule K V}
    (h : P.u ∈ perp O.B U) (k : P.v ∈ perp O.B U) {z : V}
    (m : z ∈ perp O.B U) (r : O.B z P.u = 0) {a : K} (s : Singular O (chart P z a)) :
    Extends O U (chart P z a) := by
  refine ⟨?_,s,(perp O.B U).add_mem m
    ((perp O.B U).add_mem k ((perp O.B U).smul_mem a h))⟩
  exact fun n => one_ne_zero ((chart_unit P r a).symm.trans (O.B.flip_zero (h _ n)))

theorem chart_family [Finite K] [Finite V] {U : Submodule K V} (d : ℕ)
    (hd : finrank K U ≤ d) (P : Pair O) (h : P.u ∈ perp O.B U) (k : P.v ∈ perp O.B U) :
    ∃ f : Fin (Nat.card K ^ (finrank K V - (d+2))) ↪ V,
      ∀ i, Extends O U (f i) ∧ O.B (f i) P.u = 1 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let L := U ⊔ plane K P.u P.v
  let W := perp O.B L
  have a (z : W) : O.B z.val P.u = 0 :=
    z.property _ (Submodule.mem_sup_right (Submodule.mem_sup_left (mem_span_singleton_self _)))
  have b (z : W) : O.B z.val P.v = 0 :=
    z.property _ (Submodule.mem_sup_right (Submodule.mem_sup_right (mem_span_singleton_self _)))
  choose c s using fun z => chart_exists P (a z) (b z)
  let j (z : W) := chart P z.val (c z)
  have i : Function.Injective j :=
    fun z w e => Subtype.ext (chart_unique P (b z) (b w) e).1
  have bound : finrank K V - (d+2) ≤ finrank K W := by
    have t : finrank K L ≤ d+2 := (finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add hd (plane_size K _ _))
    have u : finrank K L + finrank K W = finrank K V := codimension O.B L
    omega
  letI := Fintype.ofFinite W
  have card : Fintype.card (Fin (Nat.card K ^ (finrank K V - (d+2)))) ≤ Fintype.card W := by
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := K) (V := W)]
    exact Nat.pow_le_pow_right Nat.card_pos bound
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le card
  refine ⟨l.trans ⟨j,i⟩,fun v => ⟨?_,chart_unit P (a (l v)) _⟩⟩
  exact chart_extends P h k (fun _ m => (l v).property _ (Submodule.mem_sup_left m))
    (a (l v)) (s (l v))

theorem many_extensions [Finite K] [Finite V] (O : Model K V) (hi : 11 ≤ finrank K V)
    (U : Submodule K V) (d : ℕ) (hd : finrank K U ≤ d) (small : d ≤ 2) :
    ∃ f : Fin (Nat.card K ^ (finrank K V - (d+2))) ↪ V, ∀ i, Extends O U (f i) := by
  obtain ⟨P,h,k⟩ := spare O U (by omega)
  obtain ⟨f,r⟩ := chart_family d hd P h k
  exact ⟨f,fun i => (r i).1⟩

end QIso.Supplement.Recognition
