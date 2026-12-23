import Quasigroup.FlagFrameNarrow

/-! All branches of a local split use the same new flags, changing only the left translation. Extra representatives are safe because every child subgroup lies in the parent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}
variable {S : F.stabilizer → Prop}

def Divide (τ : ℝ) (S : F.stabilizer → Prop) :=
  ∃ (H : Atlas A) (t : ℝ) (M : Finset F.stabilizer),
    FlagBudget.Move τ F.record H.record t ∧ H.stabilizer ≤ F.stabilizer ∧
    (0 < M.card → Real.logb 2 M.card ≤ t) ∧
    ∀ g, S g → ∃ a ∈ M, (a⁻¹*g).val ∈ H.stabilizer

theorem from_test (j : F.Key) {P : AddAut (F.block j).V → Prop}
    (test : j.2.val.slot.Test τ t P)
    (L : Finset (AddAut (F.block j).V)) (cost : 0 < L.card → Real.logb 2 L.card ≤ t)
    (covers : ∀ g, S g → ∃ a ∈ L, P (a⁻¹ * F.diagonal g j)) : F.Divide τ S := by
  obtain ⟨H,u,v,e⟩ := F.narrow j test
  refine ⟨H,t,L.image (F.single j),u,v,fun p =>
    (logCount_mono card_image_le).trans (cost (p.trans_le card_image_le)),?_⟩
  intro g m
  obtain ⟨a,h,k⟩ := covers _ m
  refine ⟨_,mem_image_of_mem _ h,(e _).mpr ?_⟩
  dsimp only
  rwa [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,F.at_single]

theorem finish (j : F.Key) (small : j.2.val.slot.mass.val ≤ 20*τ) : F.Divide τ S := by
  letI := Fintype.ofFinite (AddAut (F.block j).V)
  apply F.from_test j (Slice.small small) univ
  · intro _
    rw [card_univ,← Nat.card_eq_fintype_card]
    exact j.2.val.slot.fixed_count
  exact fun g _ => ⟨_,mem_univ _,inv_mul_cancel (F.diagonal g j)⟩

theorem candidates (j : F.Key) {P : AddAut (F.block j).V → Prop} {Y : Type w}
    (test : j.2.val.slot.Test τ t P)
    (value : AddAut (F.block j).V → Y) (L : Finset Y)
    (cost : 0 < L.card → Real.logb 2 L.card ≤ t)
    (covers : ∀ g, S g → value (F.diagonal g j) ∈ L)
    (attained : ∀ y ∈ L, ∃ a, value a = y)
    (recover : ∀ a b, value a = value b → P (a⁻¹*b)) : F.Divide τ S := by
  let get : ↥L → AddAut (F.block j).V := fun y => (attained y.val y.property).choose
  have c : (L.attach.image get).card ≤ L.card := card_image_le.trans_eq card_attach
  apply F.from_test j test (L.attach.image get)
  · exact fun p => (logCount_mono c).trans (cost (p.trans_le c))
  intro g h
  let y : ↥L := ⟨_,covers _ h⟩
  exact ⟨get y,mem_image_of_mem _ (mem_attach _ _),recover _ _
    (attained y.val y.property).choose_spec⟩

end Atlas

end QIso.FlagFrame

