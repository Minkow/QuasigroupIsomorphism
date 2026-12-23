import Quasigroup.JointWeights

/-! Distinct lifts modulo the centralizer have distinct joint
weights. This bounds the residual kernel without counting homomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor Subgroup
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {B Z : Subgroup G} (ab : ∀ x y : Z, x*y = y*x)
    (center : ∀ b : B, ∀ z : Z, Commute b.val z.val)
    (free : FreeOn ρ Z)

variable {Q : Type w} [Group Q] (π : G →* Q) (ker : π.ker = Z)
    (sur : Function.Surjective π) (T : Subgroup Q)
    (comm : ∀ t : T, ∀ x ∈ B, π x * t.val = t.val * π x)
    (exact : centralizer (B : Set G) ⊓ T.comap π ≤ Z)

def lift (t : T) := (sur t.val).choose

theorem lift_ok (t : T) : π (lift π sur T t) = t.val := (sur t.val).choose_spec

def label (t : T) (b : B) : Z :=
  ⟨⁅b.val,lift π sur T t⁆,by
    rw [←ker,MonoidHom.mem_ker,map_commutatorElement,lift_ok]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (comm t b.val b.property)⟩

include exact in
theorem label_inj : Function.Injective (label π ker sur T comm) := by
  intro s t e
  let x := lift π sur T s
  let y := lift π sur T t
  have h : x⁻¹*y ∈ centralizer (B : Set G) := by
    apply mem_centralizer_iff.mpr
    intro b m
    have f : b*x*b⁻¹*x⁻¹ = b*y*b⁻¹*y⁻¹ :=
      congrArg Subtype.val (congrFun e ⟨b,m⟩)
    have k : b*(x⁻¹*y)*b⁻¹ = x⁻¹*y := by
      calc
        _ = (b*x*b⁻¹*x⁻¹*x)⁻¹ * (b*y*b⁻¹*y⁻¹*y) := by group
        _ = _ := by rw [f]; group
    exact mul_inv_eq_iff_eq_mul.mp k
  have mem : x⁻¹*y ∈ T.comap π := by
    rw [Subgroup.mem_comap,map_mul,map_inv]
    unfold x y
    rw [lift_ok,lift_ok]
    exact T.mul_mem (T.inv_mem s.property) t.property
  have r := exact ⟨h,mem⟩
  rw [←ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at r
  exact Subtype.ext ((lift_ok π sur T s).symm.trans (r.trans (lift_ok π sur T t)))

theorem matrix (ρ : Rep G M) (t : T) :
    act ρ (lift π sur T t) ∈ weight ρ (label π ker sur T comm t) := by
  intro b
  rw [on_element,← map_mul]
  exact congrArg _ (show b.val*lift π sur T t*b.val⁻¹ =
    ⁅b.val,lift π sur T t⁆*lift π sur T t by rw [commutatorElement_def,inv_mul_cancel_right])

include center ab free exact ker sur comm in
theorem residual [Finite M] [Nontrivial M] [Finite Q] {p a : ℕ} (size : Small M p a) :
    Nat.card T ≤ a*a := by
  apply weight_count ab center free size _ (label_inj π ker sur T comm exact)
  intro t z
  have h := matrix (B := B) π ker sur T comm ρ t
  rw [z,AddSubgroup.mem_bot] at h
  obtain ⟨x,ne⟩ := exists_ne (0 : M)
  apply ne
  simpa only [h,AddMonoidHom.zero_apply] using (act_cancel ρ (lift π sur T t) x).symm

end QIso.Soluble.Linear
