import Supplement.LowPolar.RankOne

/-!
# Two partners for one singular vector

A nonzero vector in the complement gives a second partner in
dimension at least three. In a hyperbolic plane use a nonzero
admissible coefficient when available.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Recognition

def Partners (O : Model K V) := ∃ P Q : Pair O, P.u = Q.u ∧ P.v ≠ Q.v

omit [Finite K] in
theorem complement (P : Pair O) (d : 3 ≤ finrank K V) : Partners O := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := finrank_pos_iff.mp (show 0 < finrank K P.part.rest by rw [P.rank] at d; omega)
  obtain ⟨z,nz⟩ := exists_ne (0 : P.part.rest)
  have r := (P.part.orth _).mp z.property
  have a : O.B z P.u = 0 := by
    apply O.B.flip_zero
    have f := r (1,0)
    change O.B ((1 : K) • P.u + (0 : K) • P.v) z = 0 at f
    rwa [one_smul,zero_smul,add_zero] at f
  have b : O.B z P.v = 0 := by
    apply O.B.flip_zero
    have f := r (0,1)
    change O.B ((0 : K) • P.u + (1 : K) • P.v) z = 0 at f
    rwa [zero_smul,one_smul,zero_add] at f
  obtain ⟨c,s⟩ := chart_exists P a b
  refine ⟨P,⟨P.u,chart P z c,P.uu,s.1,chart_unit P a c,P.qu,s.2⟩,rfl,?_⟩
  change P.v ≠ chart P z c
  intro t
  have h := chart_coeff P b c
  rw [←t,P.vv] at h
  rw [chart,←h,zero_smul,add_zero] at t
  exact nz (Subtype.ext (add_eq_right.mp t.symm))

omit [Finite K] [Finite V] in
theorem scalar_partner (P : Pair O) {a : K} (n : a ≠ 0) (s : Admissible O a) :
    Partners O := by
  have l := (admissible_iff (O := O) ⟨P.uu,P.qu⟩ ⟨P.vv,P.qv⟩ P.vu a).mpr s
  have b : O.B (P.v + a • P.u) P.u = 1 := by
    rw [O.B.add_left,P.vu,O.B.scale_left,P.uu,mul_zero,add_zero]
  refine ⟨P,⟨P.u,P.v + a • P.u,P.uu,l.1,b,P.qu,l.2⟩,rfl,?_⟩
  change P.v ≠ P.v + a • P.u
  exact fun e => (smul_ne_zero n (pair_nz P).1) (add_eq_left.mp e.symm)

omit [Finite K] [Finite V] in
theorem split_partner (P : Pair O) (t : SplitCase O) : Partners O := by
  rcases t with ⟨c,h⟩|t
  · have r : ¬ O.s.Skew := fun l => h (l.identity c)
    unfold Parabolic.Shape.Skew at r
    push_neg at r
    obtain ⟨a,p⟩ := r
    exact scalar_partner P p ⟨by rw [map_add,O.s.star_star,add_comm],
      fun m => (h ((O.extra m).1.identity c)).elim⟩
  have s := O.vanishes (t (P.v + (1 : K) • P.u))
  exact scalar_partner P one_ne_zero
    ((admissible_iff (O := O) ⟨P.uu,P.qu⟩ ⟨P.vv,P.qv⟩ P.vu 1).mp s)

variable [Finite T] [IsSimpleGroup T]

theorem split_two (d : finrank K V = 2) (s : SplitCase O)
    (e : T ≃* Projectivization (fullGroup O)) : Threshold.Square T := by
  obtain ⟨C⟩ := full_chart s 1 (by omega)
  let P : Pair O := ⟨PolarPair.E C 0,PolarPair.F C 0,(PolarPair.singE C 0).1,
    (PolarPair.singF C 0).1,by rw [PolarPair.FE,if_pos rfl],
    (PolarPair.singE C 0).2,(PolarPair.singF C 0).2⟩
  obtain ⟨P,Q,a,b⟩ := split_partner P s
  exact rank_one P Q a b e (by omega) (Or.inl (by omega))

theorem three_four (lo : 3 ≤ finrank K V) (hi : finrank K V ≤ 4)
    (e : T ≃* Projectivization (fullGroup O)) : Threshold.Square T := by
  by_cases k : finrank K V ≤ 3 ∨ ∀ x, O.s.σ x = x
  · obtain ⟨P⟩ := PolarIndex.pair O lo
    obtain ⟨P,Q,a,b⟩ := complement P lo
    exact rank_one P Q a b e hi k
  push_neg at k
  rcases le_or_gt (Nat.card K) 3 with s|s
  · exact small (by omega) e s
  obtain ⟨C⟩ := full_chart (O := O) (Or.inl k.2) 2 (by omega)
  have z := triangular (d := 19) e ((Nat.mul_le_mul hi (Nat.succ_le_succ hi)).trans (by decide))
  exact long_bound C s e (z.trans (Nat.le_mul_of_pos_left _ (by decide)))

end QIso.Supplement.LowPolar
