import Supplement.BinaryBasis

/-!
# Similarity over identified finite fields

All changes of basis below retain the supplied field identification.
Matching anisotropic planes can involve a shear, including when the
two forms have the same printed coefficients before the change of field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Quadratic
open Module Polar Binary
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {L W : Type v} [Field L] [AddCommGroup W] [Module L W]
  {O : Model K V} {D : Model L W}

def Similar (O : Model K V) (D : Model L W) (τ : K ≃+* L) : Prop :=
  ∃ (C : Coordinates K V L W) (c : Lˣ), C.field = τ ∧ ∀ x, D.q (C.e x) = c.val * τ (O.q x)

def shear (t : L) (h : 1-2*t ≠ 0) : (L × L) ≃ₗ[L] (L × L) :=
  let f : (L × L) →ₗ[L] (L × L) := {
    toFun := fun x => (x.1+t*x.2,(1-2*t)*x.2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro a x; ext <;> simp <;> ring }
  LinearEquiv.ofInjectiveOfFinrankEq f (by
    rintro ⟨a,b⟩ ⟨x,y⟩ eq
    change (a+t*b,(1-2*t)*b) = (x+t*y,(1-2*t)*y) at eq
    have e := mul_left_cancel₀ h (congrArg Prod.snd eq)
    subst y
    exact Prod.ext (add_right_cancel (congrArg Prod.fst eq)) rfl) rfl

def moveBasis (τ : K ≃+* L) (T : (K × K) ≃ₗ[K] V) (U : (L × L) ≃ₗ[L] W)
    (t : L) (h : 1-2*t ≠ 0) : Coordinates K V L W where
  field := τ
  e := ((T.symm.toAddEquiv.trans (τ.toAddEquiv.prodCongr τ.toAddEquiv)).trans
    (shear t h).toAddEquiv).trans U.toAddEquiv
  scale a x := by
    change U (shear t h (τ (T.symm (a • x)).1,τ (T.symm (a • x)).2)) =
      τ a • U (shear t h (τ (T.symm x).1,τ (T.symm x).2))
    rw [T.symm.map_smul,←U.map_smul,←(shear t h).map_smul]
    apply congrArg U
    apply congrArg (shear t h)
    exact Prod.ext (map_mul τ a (T.symm x).1) (map_mul τ a (T.symm x).2)

theorem move_apply (τ : K ≃+* L) (T : (K × K) ≃ₗ[K] V) (U : (L × L) ≃ₗ[L] W)
    (t : L) (h : 1-2*t ≠ 0) (a b : K) :
    (moveBasis τ T U t h).e (T (a,b)) = U (τ a + t * τ b,(1-2*t)*τ b) := by
  change U (shear t h (τ (T.symm (T (a,b))).1,τ (T.symm (T (a,b))).2)) = _
  rw [T.symm_apply_apply]
  rfl

theorem plane [Finite V] [Finite W] [Finite L] (τ : K ≃+* L)
    (m : O.marked = true) (s : D.marked = true)
    (dim : finrank K V = 2) (deg : finrank L W = 2)
    (a : Anisotropic O) (b : Anisotropic D) : Similar O D τ := by
  obtain ⟨T,k,d,hk,hd,o⟩ := basis dim m a
  obtain ⟨U,l,e,hl,he,r⟩ := basis deg s b
  have irr : Irred (τ d) := by
    intro y hy
    obtain ⟨x,rfl⟩ := τ.surjective y
    apply hd x
    apply τ.injective
    simpa [curve] using hy
  obtain ⟨t,nz,eq⟩ := cover irr he
  have pos := (map_ne_zero_iff τ τ.injective).mpr hk
  refine ⟨moveBasis τ T U t nz,Units.mk0 (l/τ k) (div_ne_zero hl pos),rfl,fun x => ?_⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := T.surjective x
  rw [move_apply,r,o,map_mul,Units.val_mk0,←mul_assoc,div_mul_cancel₀ _ pos]
  apply congrArg (l * ·)
  unfold poly
  simp only [map_mul,map_add,eq]
  unfold shift curve
  ring

theorem line [Finite V] [Finite W] (τ : K ≃+* L)
    (m : O.marked = true) (s : D.marked = true)
    (dim : finrank K V = 1) (eq : finrank K V = finrank L W)
    (a : Anisotropic O) (b : Anisotropic D) : Similar O D τ := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  obtain ⟨x,nx⟩ := exists_ne (0 : V)
  let F := matchingBasis τ eq
  have n : F.e x ≠ 0 := (map_ne_zero_iff F.e F.e.injective).mpr nx
  have t := (map_ne_zero_iff τ τ.injective).mpr (a x nx)
  refine ⟨F,Units.mk0 (D.q (F.e x)/τ (O.q x)) (div_ne_zero (b _ n) t),rfl,fun y => ?_⟩
  let f := LinearMap.toSpanSingleton K V x
  have inj : Function.Injective f := (injective_iff_map_eq_zero _).mpr
    (fun z e => (smul_eq_zero.mp (show z • x = 0 from e)).resolve_right nx)
  obtain ⟨z,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank K K = finrank K V by rw [dim,finrank_self])).mp inj y
  change D.q (F.e (z • x)) = _ * τ (O.q (z • x))
  rw [F.scale,(data s).homogeneous,(data m).homogeneous,map_mul,map_mul,Units.val_mk0]
  change τ z * τ z * _ = _
  rw [mul_left_comm,div_mul_cancel₀ _ t]

end QIso.Supplement.Quadratic
