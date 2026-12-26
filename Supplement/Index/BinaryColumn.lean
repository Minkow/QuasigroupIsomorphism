import Supplement.Index.ColumnMoves
import Supplement.Recognition.DualCover

/-!
# A binary column has common support in any short action

Two distinct nonzero vectors are independent over a two-element
field. The stabilizer of the covector acts doubly transitively
on the nonzero translations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}
theorem weaken {d : ℕ} (hi : 4 < d) : 2 < d := by omega

variable [Finite K] (hi : 4 < finrank K V)
variable {X : Type w} (ρ : Special K V →* Equiv.Perm X) (two : Nat.card K = 2)
  [Finite X] (short : Nat.card X < 2*(2^(finrank K V - 1)-1))

omit [Finite V] [Finite K] in
theorem binary_off (two : Nat.card K = 2) {x y : V} (n : y ≠ 0) (d : x ≠ y) :
    y ∉ (K ∙ x : Submodule K V) := by
  intro h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
  have nz : c ≠ 0 := fun h => n (by rw [h,zero_smul])
  have eq : c = 1 := ((Nat.card_eq_two_iff' (0 : K)).mp two).unique nz one_ne_zero
  exact d (by rw [eq,one_smul])

include hi two in
omit [Finite X] in
theorem double (f : Dual K V) :
    letI := action (weaken hi) ρ f
    Double (LinearMap.ker f) X := by
  letI := action (weaken hi) ρ f
  intro a b c d na nb nc nd ab cd
  obtain ⟨g,p,e⟩ := transitive (weaken hi) na nc
  have n : g.val b.val ≠ 0 := g.val.map_ne_zero_iff.mpr (fun h => nb (Subtype.ext h))
  have m : c.val ≠ g.val b.val := fun t => ab (Subtype.ext (g.val.injective (e.trans t)))
  have k : finrank K (K ∙ c.val : Submodule K V) ≤ 1 :=
    (finrank_span_singleton (show c.val ≠ 0 from fun h => nc (Subtype.ext h))).le
  obtain ⟨r,s,fix,mv⟩ := move_in (weaken hi) (U := K ∙ c.val) (x := p.onKernel b) (y := d) (by omega)
    (binary_off two n m) (binary_off two (fun h => nd (Subtype.ext h)) (fun h => cd (Subtype.ext h)))
  have t := s.mul p
  refine ⟨t.onKernel,ρ (r*g),Subtype.ext ?_,Subtype.ext mv,t.equivariant (weaken hi) ρ⟩
  change r.val (g.val a.val) = c.val
  rw [e,fix _ (mem_span_singleton_self _)]

include two short in
omit [Finite K] [Finite X] in
theorem short_kernel (f : Dual K V) : Nat.card X < 2*(Nat.card (LinearMap.ker f)-1) := by
  letI : FiniteDimensional K (LinearMap.ker f) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker f),two]
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (kernel_size f)
  omega

include two short in
theorem shared {a b : LinearMap.ker f} (nb : b ≠ 0) {x : X} (m : ρ (step (weaken hi) a) x ≠ x) :
    ρ (step (weaken hi) b) x ≠ x := by
  letI := action (weaken hi) ρ f
  exact free (double hi ρ two f) (short_kernel two short f) (x := x) ⟨a,m⟩ nb

include two short in
theorem common_axis {l : Dual K V} (nl : l ≠ 0) (a : f u = 0) (b : l u = 0)
    {x : X} (m : ρ (step (weaken hi) (f := f) ⟨u,a⟩) x ≠ x) :
    ρ (step (weaken hi) (f := l) ⟨u,b⟩) x ≠ x := by
  letI := Recognition.dual_finite K V
  let D := contraSpecial K V
  let ψ := ρ.comp D.symm.toMonoidHom
  have z : 4 < finrank K (Dual K V) := by rw [Subspace.dual_finrank_eq]; exact hi
  let F := Dual.eval K V u
  have eq (r : Dual K V) (k : r u = 0) :
      D (step (weaken hi) (f := r) ⟨u,k⟩) =
        step (weaken z) (f := F) ⟨-r,show (-r) u = 0 by rw [LinearMap.neg_apply,k,neg_zero]⟩ := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro p
    apply LinearMap.ext
    intro v
    change p (v - r v • u) = (p + p u • (-r)) v
    simp [map_smul,sub_eq_add_neg,mul_comm]
  have sz : Nat.card X < 2*(2^(finrank K (Dual K V)-1)-1) := by
    rw [Subspace.dual_finrank_eq]; exact short
  have q (r : Dual K V) (k : r u = 0) :
      ψ (D (step (weaken hi) (f := r) ⟨u,k⟩)) = ρ (step (weaken hi) (f := r) ⟨u,k⟩) :=
    congrArg ρ (D.symm_apply_apply _)
  rw [←q f a,eq] at m
  rw [←q l b,eq]
  exact shared z ψ two sz (fun t => nl (neg_eq_zero.mp (congrArg Subtype.val t))) m

end QIso.Supplement.Index.Linear
