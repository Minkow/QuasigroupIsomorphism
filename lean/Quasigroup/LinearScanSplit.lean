import Quasigroup.KeySpaceIndex
import Quasigroup.TrimChoose

/-! The last t mod 4 entries are the tail. Split the computed coordinate list in a fixed order, with a separate proof even when the tail is empty. -/
set_option autoImplicit false
namespace QIso.LinearScan
open Module Trim CyclicField KeySpace FlagScan
universe u v w
variable {G : Type u} [Group G] {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} {Z W : Y → Y → K}
set_option maxHeartbeats 650000

def tag (t : ℕ) : Fin (slots t) ⊕ Fin (t%4) ≃ Fin t :=
  finSumFinEquiv.trans (finCongr (by unfold slots; omega))

def front {t : ℕ} {Z : Type*} (x : Fin t → Z) (i : Fin (slots t)) :=
  x (tag t (.inl i))

def back {t : ℕ} {Z : Type*} (x : Fin t → Z) (i : Fin (t%4)) :=
  x (tag t (.inr i))

def separate (K : Type w) [Field K] (t : ℕ) :
    (Fin t → K) ≃ₗ[K] (Fin (slots t) → K) × (Fin (t%4) → K) where
  toFun x := (front x,back x)
  invFun a := Sum.elim a.1 a.2 ∘ (tag t).symm
  left_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := (tag t).surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    cases j <;> rfl
  right_inv a := by
    ext i <;> simp [front,back]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QIso.LinearScan

