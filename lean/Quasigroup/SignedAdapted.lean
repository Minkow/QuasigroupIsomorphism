import Quasigroup.SignedCount
import Quasigroup.SignedLevi

/-! Preserving the two flag terms suffices to normalize the bounded
unipotent group. Finite injectivity provides the inverse direction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

def Adapted (K : Type u) [Field K] [DistribMulAction G (V I K)]
    (d : Side) (i j : I) (g : G) :=
  (∀ x ∈ plane K d i j, g • x ∈ plane K d i j) ∧
  (∀ x ∈ wall K d i j, g • x ∈ wall K d i j)

theorem also_back {X : Type*} [AddCommGroup X] [DistribMulAction G X] [Finite X]
    {L : AddSubgroup X} (f : ∀ x ∈ L, g • x ∈ L) : PreservesBoth L g := by
  let T := fun u : L => (⟨g • u.val,f _ u.property⟩ : L)
  have inj : Function.Injective T := fun _ _ h =>
    Subtype.ext (MulAction.injective g (congrArg Subtype.val h))
  refine ⟨f,?_⟩
  intro x h
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,h⟩
  rw [←show g • y.val = x from congrArg Subtype.val e,inv_smul_smul]
  exact y.property

omit [Fintype I] in
theorem Adapted.mul (u : Adapted K d i j g) (v : Adapted K d i j r) :
    Adapted K d i j (g*r) :=
  ⟨fun x m => by rw [mul_smul]; exact u.1 _ (v.1 x m),
    fun x m => by rw [mul_smul]; exact u.2 _ (v.2 x m)⟩

theorem stable_plane (iso : Isometry s I g)
    (a : ∀ x : K, g • atom d i x = atom d i x)
    (b : ∀ x : K, g • atom d j x = atom d j x) : Adapted K d i j g := by
  constructor
  · rintro _ ⟨x,y,rfl⟩
    rw [smul_add,a,b]
    exact ⟨x,y,rfl⟩
  intro x m
  have e : g • atom (opp (opp d)) i (1 : K) = atom (opp (opp d)) i 1 := by
    rw [opp_opp,a]
  have f : g • atom (opp (opp d)) j (1 : K) = atom (opp (opp d)) j 1 := by
    rw [opp_opp,b]
  exact ⟨(iso.reads e x).trans m.1,(iso.reads f x).trans m.2⟩

theorem Component.stable [Finite K] (F : Component s I G) (h : Adapted K d i j g) :
    ∀ u ∈ F.radicals d i j, g*u*g⁻¹ ∈ F.radicals d i j :=
  fun u m => ⟨lower_normal (also_back h.1) (also_back h.2) u m.1,F.normal.conj_mem u m.2 g⟩


end QIso.Signed
