import Quasigroup.CliffordRing

/-! A central element commutes with every element of the generated ring, including at a characteristic dividing the group order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

variable (ρ : G →* AddAut V) (N : Subgroup G)
local notation "End" => AddMonoid.End

theorem central_coeff (z : Subgroup.center N) (r : End V) (h : r ∈ algebra ρ N)
    (x : V) : ρ z.val.val (r x) = r (ρ z.val.val x) := by
  induction h using Subring.closure_induction generalizing x with
  | mem r e =>
    obtain ⟨n,rfl⟩ := e
    have c := congrArg (fun y : N => y.val) (Subgroup.mem_center_iff.mp z.property n)
    change n.val * z.val.val = z.val.val * n.val at c
    change (ρ z.val.val * ρ n.val) x = (ρ n.val * ρ z.val.val) x
    rw [←map_mul,←map_mul,c]
  | zero => exact map_zero _
  | one => rfl
  | add a b _ _ h k =>
    change ρ _ (a x + b x) = a (ρ _ x) + b (ρ _ x)
    rw [map_add,h,k]
  | neg a _ h =>
    change ρ _ (-a x) = -a (ρ _ x)
    rw [map_neg,h]
  | mul a b _ _ h k =>
    change ρ _ (a (b x)) = a (b (ρ _ x))
    rw [h,k]

variable {ρ N} {S : Submodule (algebra ρ N) V}

theorem one_vector (s : IsSimpleModule (algebra ρ N) S)
    (a b : Subgroup.center N) (x : S) (nz : x ≠ 0)
    (same : ρ a.val.val x.val = ρ b.val.val x.val) :
    ∀ y : S, ρ a.val.val y.val = ρ b.val.val y.val := by
  intro y
  obtain ⟨r,e⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp s).2 x nz y
  rw [←e]
  change ρ a.val.val (r.val x.val) = ρ b.val.val (r.val x.val)
  rw [central_coeff ρ N a _ r.property,central_coeff ρ N b _ r.property,same]

end QIso.Clifford

