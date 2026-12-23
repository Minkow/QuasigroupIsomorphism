import Quasigroup.PlaneSection

/-! The lower central sections admit the actual action of the
ambient quotient by H. Relations verified there hold on every section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

local notation "End" => AddMonoid.End
variable {t : Index s n}

def sectionAction (H : Subgroup G) [H.Normal] (t : Index s n) : G →* End (Slot H t) where
  toFun := onSlot H t
  map_one' := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := onto H t a
    rw [put_conj,map_one]
    rfl
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := onto H t y
    change onSlot H t (a*b) _ = onSlot H t a (onSlot H t b _)
    rw [put_conj,put_conj,put_conj,map_mul]
    rfl

theorem trivial (H : Subgroup G) [H.Normal] (t : Index s n) : H ≤ (sectionAction H t).ker := by
  intro g m
  rw [MonoidHom.mem_ker]
  apply AddMonoidHom.ext
  intro a
  obtain ⟨x,rfl⟩ := onto H t a
  apply (put_fixed _ _).mpr
  rw [add_comm t.val]
  exact combine (i := 1) m x.property

def quotientAction (H : Subgroup G) [H.Normal] (t : Index s n) :
    G ⧸ H →* End (Slot H t) :=
  QuotientGroup.lift H (sectionAction H t) (trivial H t)

theorem quotient_eq (g : G) (t : Index s n) :
    quotientAction H t (QuotientGroup.mk' H g) = onSlot H t g := rfl

end QIso.Weighted
