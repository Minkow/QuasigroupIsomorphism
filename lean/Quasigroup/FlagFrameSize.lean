import Quasigroup.FlagFrameSlice

/-! Preimages of subspaces inside one quotient interval. Pairing the lower part with the chosen section proves every size identity without normalizing bases globally. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
namespace Slice
variable (D : Slice B)

def pre (Y : AddSubgroup D.axis.V) : Flat B :=
  D.hi ⊓ (Y.comap D.read).toZModSubmodule B.p

theorem mem (Y : AddSubgroup D.axis.V) (x : B.V) :
    x ∈ D.pre Y ↔ x ∈ D.hi ∧ D.read x ∈ Y := Iff.rfl

theorem lower (Y : AddSubgroup D.axis.V) : D.lo ≤ D.pre Y := by
  intro x h
  exact (D.mem Y x).mpr ⟨D.lt.le h,by rw [show D.read x = 0 from D.vanishes h]; exact Y.zero_mem⟩

theorem upper (Y : AddSubgroup D.axis.V) : D.pre Y ≤ D.hi := inf_le_left

theorem pre_top : D.pre ⊤ = D.hi :=
  le_antisymm (D.upper _) (fun _ h => ⟨h,AddSubgroup.mem_top _⟩)

theorem pre_bot : D.pre ⊥ = D.lo :=
  le_antisymm (fun _ h => (D.read_zero h.1).mp (AddSubgroup.mem_bot.mp h.2)) (D.lower _)

theorem pre_le (Y Z : AddSubgroup D.axis.V) : D.pre Y ≤ D.pre Z ↔ Y ≤ Z := by
  constructor
  · intro h x m
    have u := h ((D.mem Y _).mpr ⟨D.write_in x,by rwa [read_write]⟩)
    have v := ((D.mem Z _).mp u).2
    rwa [read_write] at v
  exact fun h _ t => ⟨t.1,h t.2⟩

def pair (Y : AddSubgroup D.axis.V) : ↥(D.pre Y) ≃ ↥D.lo × ↥Y where
  toFun x := (⟨x.val-D.write (D.read x.val),D.residue x.property.1⟩,
    ⟨D.read x.val,x.property.2⟩)
  invFun u := ⟨u.1.val+D.write u.2.val,(D.mem _ _).mpr
    ⟨D.hi.add_mem (D.lt.le u.1.property) (D.write_in _),by
      rw [map_add,D.vanishes u.1.property,zero_add,read_write]; exact u.2.property⟩⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv u := by
    have t : D.read (u.1.val+D.write u.2.val) = u.2.val := by
      rw [map_add,D.vanishes u.1.property,zero_add,read_write]
    apply Prod.ext
    · apply Subtype.ext
      dsimp
      rw [t,add_sub_cancel_right]
    exact Subtype.ext t

theorem pre_size (Y : AddSubgroup D.axis.V) :
    Nat.card (D.pre Y) = Nat.card D.lo * Nat.card Y :=
  (Nat.card_congr (D.pair Y)).trans (Nat.card_prod _ _)

theorem size : Nat.card D.hi = Nat.card D.lo * Nat.card D.axis.V := by
  have h := D.pre_size ⊤
  rwa [pre_top,Nat.card_congr (AddSubgroup.topEquiv (G := D.axis.V)).toEquiv] at h

end Slice

end QIso.FlagFrame

