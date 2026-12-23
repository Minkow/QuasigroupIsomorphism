import Supplement.RankCriterion
import Quasigroup.CliffordCommutant
import Quasigroup.CliffordPlain

/-!
# Rank-one operators in the natural matrix groups

The frozen proof constructs the operators on a copy inside a tensor
marginal. First transfer their action to arbitrary invariant additive
subgroups of the copy. Then specialize to the tautological copy.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w
variable {p : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

section
variable {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
  {E : Embedded N} {K : Type v} [Field K] [Module K E.U]
  (lin : E.Over K)

theorem operator_add {f : E.U → E.U} (h : E.operator f) (x y : E.U) :
    f (x+y) = f x + f y := by
  obtain ⟨r,t⟩ := h
  apply E.inj
  rw [←t,map_add,smul_add,t,t,map_add]

theorem operator_stable {f : E.U → E.U} (h : E.operator f)
    (H : AddSubgroup E.U) (s : Stable (E.aut lin).range H)
    (x : E.U) (hx : x ∈ H) : f x ∈ H := by
  have st (g : N) (z : Q.X) (hz : z ∈ H.map E.inc) :
      Q.Marginal.subtype g.val z ∈ H.map E.inc := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨_,s _ ⟨g,rfl⟩ _ hy,E.eqn g y⟩
  obtain ⟨r,t⟩ := h
  have m := ring_stable _ _ _ st _ r.property (E.inc x) ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := m
  exact E.inj (e.trans (t x)) ▸ hy

theorem from_rank (a : E.RankOne K) : MatrixUnit (E.aut lin).range := by
  obtain ⟨u,f,nz,onto,w⟩ := a
  have t : E.operator (fun x => f x • u) := by simpa only [one_mul] using w 1
  let l : Dual K E.U := {
    toFun := f
    map_add' x y := smul_left_injective K nz ((operator_add t x y).trans (add_smul _ _ _).symm)
    map_smul' c x := by
      apply smul_left_injective K nz
      change f (c • x) • u = (c * f x) • u
      rw [mul_smul]
      exact (Embedded.commute (E.scalar lin c) t x).symm }
  exact ⟨u,l,nz,onto,fun H s x hx c => operator_stable lin (w c) H s x hx⟩

end

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

def Natural (T : Subgroup (V ≃ₗ[K] V)) : Prop :=
  T = LinearEquiv.det.ker ∨
    ∃ O : Polar.Model K V, T = ⁅Embedded.isometries O,Embedded.isometries O⁆

theorem Natural.unit (p : ℕ) [Fact p.Prime] [CharP K p] [Finite V] [Nontrivial V]
    {T : Subgroup (V ≃ₗ[K] V)} (h : Natural T) (big : 9 ≤ finrank K V) : MatrixUnit T := by
  letI : Module (ZMod p) V := SmallIndex.prime p K V
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  letI : DistribMulAction T V := DistribMulAction.compHom V (additive T.subtype)
  letI : Finite T := Finite.of_injective (fun f : T => fun x => f.val x)
    (fun _ _ e => Subtype.ext (LinearEquiv.ext (congrFun e)))
  let P := plain p T V V
  let N : Subgroup P.Marginal := ⊤
  let E : Embedded N := {
    U := V
    act := action N
    inc := AddMonoidHom.id V
    inj := Function.injective_id
    eqn := fun _ _ => rfl }
  have lin : E.Over K := by
    intro g c x
    obtain ⟨u,h⟩ := g.val.property
    have e (y : V) : u.val y = E.act g y := DFunLike.congr_fun h y
    exact (e _).symm.trans ((map_smul u.val c x).trans (congrArg (fun y : V => c • y) (e x)))
  have eq : (E.aut lin).range = T := by
    ext f
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨u,t⟩ := g.val.property
      have e : u.val = E.aut lin g := LinearEquiv.ext (fun x => DFunLike.congr_fun t x)
      rw [←e]
      exact u.property
    intro m
    exact ⟨⟨P.singleMap ⟨f,m⟩,Subgroup.mem_top _⟩,LinearEquiv.ext (fun _ => rfl)⟩
  rw [←eq]
  apply from_rank lin
  rcases h with l|⟨O,o⟩
  · exact Embedded.linear_rank lin (eq.trans l) ((by decide : 2 ≤ 9).trans big)
  exact Embedded.form_rank lin (eq.trans o) big

end QIso.Supplement
