import Quasigroup.FinestAction

/-! The map from one source block to its new position is a linear isomorphism, with an exact multiplication rule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {I : Type v} [Fintype I]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
  {U : Type v} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
  (b : V ≃ₗ[ZMod p] (I → U)) (perm : Permutes b (⊤ : Subgroup G))

omit [Fintype I] [Nontrivial U] in
theorem onto (i : I) (y : U) : ∃ x, b x i = y :=
  ⟨b.symm (fun _ => y),by rw [b.apply_symm_apply]⟩

def read (g : G) (i : I) (x : U) :=
  b (g • b.symm (fun _ => x)) (action b perm g i)

theorem formula (g : G) (i : I) (x : V) :
    read b perm g i (b x i) = b (g • x) (action b perm g i) :=
  carries b perm g i (by rw [b.apply_symm_apply])

theorem identity (i : I) (x : U) : read b perm (1 : G) i x = x := by
  rw [read,one_smul,b.apply_symm_apply]

theorem product (g h : G) (i : I) (x : U) :
    read b perm (g*h) i x =
      read b perm g (action b perm h i) (read b perm h i x) := by
  obtain ⟨y,rfl⟩ := onto b i x
  rw [formula,formula,formula,mul_smul,map_mul,Equiv.Perm.mul_apply]

def additive (g : G) (i : I) : U ≃+ U where
  toFun := read b perm g i
  invFun := read b perm g⁻¹ (action b perm g i)
  left_inv x := by rw [←product,inv_mul_cancel,identity]
  right_inv x := by
    have t := product b perm g g⁻¹ (action b perm g i) x
    rw [mul_inv_cancel,identity,←Equiv.Perm.mul_apply,←map_mul,inv_mul_cancel,map_one,
      Equiv.Perm.one_apply] at t
    exact t.symm
  map_add' x y := by
    obtain ⟨v,rfl⟩ := onto b i x
    obtain ⟨w,rfl⟩ := onto b i y
    rw [←Pi.add_apply,←map_add,formula,formula,formula,smul_add,map_add,Pi.add_apply]

def move (g : G) (i : I) : U ≃ₗ[ZMod p] U :=
  (additive b perm g i).toLinearEquiv
    (fun c x => map_smul ((additive b perm g i).toAddMonoidHom.toZModLinearMap p) c x)

theorem move_eq (g : G) (i : I) (x : V) :
    move b perm g i (b x i) = b (g • x) (action b perm g i) :=
  formula b perm g i x

theorem move_product (g h : G) (i : I) (x : U) :
    move b perm (g*h) i x =
      move b perm g (action b perm h i) (move b perm h i x) :=
  product b perm g h i x

end QIso.Finest

