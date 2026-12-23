import Supplement.FrameCenter

/-!
# Sizes of linear subgroups and their commuting algebras
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Clifford
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {P : Subgroup (AddAut V)} (A : Frame P K)
  {U N D : Subgroup P} {S T : Set P}

def width (S : Set P) := finrank K (A.space S)

theorem commute {S T : Set P} (h : ∀ x ∈ S, ∀ y ∈ T, x*y = y*x) :
    ∀ a ∈ A.space S, ∀ b ∈ A.space T, a*b = b*a := by
  have t (y : P) (hy : y ∈ T) (j : y ∈ A.H) :
      A.space S ≤ Subalgebra.centralizer K {A.matrix y j} := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,hx,i,rfl⟩
    apply (Subalgebra.mem_centralizer_iff K).mpr
    rintro _ rfl
    exact LinearMap.ext fun z => DFunLike.congr_fun (congrArg Subtype.val (h x hx y hy).symm) z
  have e : A.space T ≤ Subalgebra.centralizer K (A.space S : Set (End K V)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨y,hy,j,rfl⟩
    apply (Subalgebra.mem_centralizer_iff K).mpr
    intro a ha
    exact ((Subalgebra.mem_centralizer_iff K).mp (t y hy j ha) _ (Set.mem_singleton _)).symm
  exact fun a ha _ hb => (Subalgebra.mem_centralizer_iff K).mp (e hb) a ha

theorem scalar {x : P} (hx : x ∈ A.H) {N : Subgroup P} (n : N.Normal)
    (m : x ∈ N) (center : ∀ y ∈ N, y*x = x*y) : ∃ c : K, ∀ v, x.val v = c • v := by
  let a : A.space N := ⟨_,A.belongs hx m⟩
  have h : ∀ b : A.space N, b*a = a*b := by
    intro b
    exact Subtype.ext (A.commute (S := N) (T := {x})
      (fun y hy _ hz => (Set.mem_singleton_iff.mp hz).symm ▸ center y hy)
      b.val b.property _ (A.belongs hx (Set.mem_singleton x)))
  obtain ⟨c,e⟩ := A.central N n a h
  exact ⟨c,fun v => DFunLike.congr_fun (congrArg Subtype.val e.symm) v⟩

def Z := A.H ⊓ centralizer (A.H : Set P)

instance normalZ : A.Z.Normal := normal_inf_normal _ _

theorem scalar_of_Z {x : P} (m : x ∈ A.Z) : ∃ c : K, ∀ v, x.val v = c • v :=
  A.scalar m.1 (N := A.H) inferInstance m.1 (mem_centralizer_iff.mp m.2)

theorem in_Z {x : P} (m : x ∈ A.H) {c : K} (h : ∀ v, x.val v = c • v) : x ∈ A.Z := by
  refine ⟨m,mem_centralizer_iff.mpr (fun g hg => Subtype.ext (AddEquiv.ext fun v => ?_))⟩
  change g.val (x.val v) = x.val (g.val v)
  rw [h,h,A.linear hg]

theorem center_le_Z {x : P} (n : N.Normal) (sub : N ≤ A.H)
    (m : x ∈ N) (cent : ∀ y ∈ N, y*x = x*y) : x ∈ A.Z := by
  obtain ⟨_,h⟩ := A.scalar (sub m) n m cent
  exact A.in_Z (sub m) h

theorem card_Z [Finite K] : Nat.card A.Z ≤ Nat.card K := by
  choose c hc using fun x : A.Z => A.scalar_of_Z x.property
  apply Nat.card_le_card_of_injective c
  intro x y h
  exact Subtype.ext (Subtype.ext (AddEquiv.ext fun z => by rw [hc x,hc y,h]))

variable [Finite V]

theorem width_pos [Nontrivial V] (S : Set P) : 0 < A.width S := by
  letI : FiniteDimensional K (A.space S) := Module.Finite.of_finite
  exact finrank_pos

theorem width_le (S : Set P) : A.width S ≤ finrank K V ^ 2 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have h := (A.space S).toSubmodule.finrank_le
  change finrank K (A.space S) ≤ finrank K (V →ₗ[K] V) at h
  rwa [finrank_linearMap,←sq] at h

theorem group_order (sub : N ≤ A.H) :
    Nat.card N ≤ Nat.card K ^ A.width N := by
  letI : FiniteDimensional K (A.space N) := Module.Finite.of_finite
  let f (x : N) : A.space N := ⟨_,A.belongs (sub x.property) x.property⟩
  have inj : Function.Injective f :=
    fun x y e => Subtype.ext (Subtype.ext (AddEquiv.ext
      (fun z => DFunLike.congr_fun (congrArg Subtype.val e) z)))
  exact (Nat.card_le_card_of_injective _ inj).trans_eq (Module.natCard_eq_pow_finrank (K := K))

theorem at_least_two [Nontrivial V] (sub : N ≤ A.H) (nz : ¬N ≤ A.Z) : 2 ≤ A.width N := by
  by_contra! e
  have d : finrank K (A.space N) = 1 := Nat.le_antisymm (Nat.le_of_lt_succ e) (A.width_pos N)
  have t := Subalgebra.finrank_eq_one_iff.mp d
  apply nz
  intro g m
  have r := A.belongs (S := N) (sub m) m
  rw [t,Algebra.mem_bot] at r
  obtain ⟨c,h⟩ := r
  exact A.in_Z (sub m) (c := c) (fun x => DFunLike.congr_fun h.symm x)

theorem conj_le [Finite K] (g : P) (h : ∀ x ∈ S, g*x*g⁻¹ ∈ T) : A.width S ≤ A.width T := by
  letI : FiniteDimensional K (A.space S) := Module.Finite.of_finite
  letI : FiniteDimensional K (A.space T) := Module.Finite.of_finite
  let f : A.space S → A.space T := fun x => ⟨_,A.move_space g h x.property⟩
  have t := Nat.card_le_card_of_injective f
    (fun _ _ e => Subtype.ext (A.move_inj g (congrArg Subtype.val e)))
  rw [Module.natCard_eq_pow_finrank (K := K) (V := A.space S),
    Module.natCard_eq_pow_finrank (K := K) (V := A.space T)] at t
  exact (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := K))).mp t

theorem consume [Nontrivial V] (irr : (motion P.subtype ⊤).Irreducible)
    (prim : (motion P.subtype ⊤).Primitive) (n : N.Normal) (le : N ≤ U)
    (dl : D ≤ U) (dc : D ≤ centralizer (N : Set P)) :
    A.width N * A.width D ≤ A.width U :=
  product_dimension (A.simple irr prim N n) (A.central N n)
    (A.commute (fun x hx _ hy => mem_centralizer_iff.mp (dc hy) x hx))
    (A.monotone le) (A.monotone dl)

end QIso.Supplement.Matrix.Frame
