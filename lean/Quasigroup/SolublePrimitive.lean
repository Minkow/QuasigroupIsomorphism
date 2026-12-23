import Quasigroup.MinimalSoluble

/-! A primitive soluble permutation group has polynomial order
under the same two numerical inputs used for the linear estimate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble
open Equiv MulAction Subgroup Factors Overlap
universe u v

variable {X : Type u} {J : Subgroup (Perm X)} {N : Subgroup J} [N.Normal]

theorem normal_transitive [IsPreprimitive J X] (move : N ≠ ⊥) :
    Overlap.Transitive J.subtype N := by
  have acts : fixedPoints N X ≠ Set.univ := by
    intro e
    apply move
    refine bot_unique fun g m => Subgroup.mem_bot.mpr (Subtype.ext (Perm.ext fun x => ?_))
    have b : x ∈ fixedPoints N X := e.symm ▸ Set.mem_univ x
    exact mem_fixedPoints.mp b ⟨g,m⟩
  haveI := IsQuasiPreprimitive.isPretransitive_of_normal (G := J) acts
  intro x y
  obtain ⟨g,t⟩ := exists_smul_eq N x y
  exact ⟨g.val,g.property,t⟩

theorem central_size [Finite X] [Nonempty X] (tr : Overlap.Transitive J.subtype N) :
    Nat.card (conjugate N).ker ≤ Nat.card X := by
  let x := Classical.arbitrary X
  let f := fun g : (conjugate N).ker => g.val.val x
  have comm (g : (conjugate N).ker) (a : J) (ha : a ∈ N) :
      g.val.val * J.subtype a = J.subtype a * g.val.val := by
    have t : (conjugate N) g.val (⟨a,ha⟩ : N) = ⟨a,ha⟩ := by
      rw [MonoidHom.mem_ker.mp g.property,MulAut.one_apply]
    have p : g.val * a * g.val⁻¹ = a := congrArg Subtype.val t
    exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp p)
  exact Nat.card_le_card_of_injective f fun g h e =>
    Subtype.ext (Subtype.ext (comm_ext tr (comm g) (comm h) x e))

omit [N.Normal] in
theorem normal_size [Finite X] [Nonempty X] {p : ℕ} (a : Elementary N p)
    (tr : Overlap.Transitive J.subtype N) :
    Nat.card N = Nat.card X := by
  let x := Classical.arbitrary X
  let f := fun g : N => g.val.val x
  have comm (g : N) (a' : J) (ha : a' ∈ N) :
      g.val.val * J.subtype a' = J.subtype a' * g.val.val :=
    congrArg (fun n : N => n.val.val) (a.comm g ⟨a',ha⟩)
  have inj : Function.Injective f :=
    fun g h e => Subtype.ext (Subtype.ext (comm_ext tr (comm g) (comm h) x e))
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨g,m,e⟩ := tr x y
    exact ⟨⟨g,m⟩,e⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

theorem primitive [Finite X] [Nonempty X] [IsSolvable J] [IsPreprimitive J X]
    {a : ℝ} (order : PrimitivePrice.{u}) (linear : PrimitiveLinear.{u} a) :
    bits J ≤ (linearConstant a+1) * Real.logb 2 (Nat.card X) := by
  rcases subsingleton_or_nontrivial J with s|s
  · have pos := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (show (1:ℝ) ≤ Nat.card X by exact_mod_cast (Nat.card_pos (α := X)))
    have nn : 0 ≤ linearConstant a + 1 := by unfold linearConstant; linarith [le_max_right a 6]
    simpa only [bits,Nat.card_unique,Nat.cast_one,Real.logb_one] using mul_nonneg nn pos
  obtain ⟨M,p,n,c,e⟩ := minimal_abelian J
  have t := normal_transitive c.nonzero
  haveI : IsSolvable (conjugate M).range :=
    solvable_of_surjective (conjugate M).rangeRestrict_surjective
  have h := soluble_linear order linear e c.irreducible
  have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by exact_mod_cast (Nat.card_pos (α := (conjugate M).ker)))
    (show (Nat.card (conjugate M).ker : ℝ) ≤ Nat.card X by exact_mod_cast central_size t)
  rw [bits_extension _ (conjugate M).rangeRestrict_surjective,MonoidHom.ker_rangeRestrict,
    add_mul,one_mul,add_comm]
  unfold bits at h
  rw [normal_size e t] at h
  exact add_le_add h bound

end QIso.Soluble
