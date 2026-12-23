import Quasigroup.FlagFrameNormalize

/-! Compute the primal annihilator of a space of linear functionals by evaluation. Its order and index exchange the two dimensions even for the zero and full subspaces. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

def pointwise (L : AddSubgroup B.V) (g : AddAut B.V) := ∀ x ∈ L, g x = x
def setwise (L : AddSubgroup B.V) (g : AddAut B.V) := ∀ x ∈ L, g x ∈ L

variable (Y : AddSubgroup (dual B).V)

def polar : AddSubgroup B.V where
  carrier := {x | ∀ f ∈ Y, value B x f = 0}
  zero_mem' f _ := map_zero (show B.V →+ ZMod B.p from f)
  add_mem' := by
    intro a b h k f m
    rw [show value B (a+b) f = value B a f + value B b f from
      map_add (show B.V →+ ZMod B.p from f) _ _,h _ m,k _ m,add_zero]
  neg_mem' := by
    intro a h f m
    rw [show value B (-a) f = -value B a f from
      map_neg (show B.V →+ ZMod B.p from f) _,h _ m,neg_zero]

theorem polar_size : Nat.card (polar B Y) = Y.index := by
  letI := Fintype.ofFinite (dual B).V
  let Z := ann (dual B).p Y
  have e : ↥(polar B Y) ≃ ↥Z := (reflexive B).toEquiv.subtypeEquiv fun x => by
    simp only [Z,ann,mem_filter,mem_univ,true_and]
    exact ⟨fun k _ m => k _ m, fun k _ m => k m⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact ann_size _

theorem polar_index : (polar B Y).index = Nat.card Y := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(polar B Y)))
  rw [AddSubgroup.index_mul_card,polar_size,mul_comm,AddSubgroup.index_mul_card,dual_order]

theorem polar_fixed (g : AddAut B.V) :
    pointwise (dual B) Y (contragredient B g) ↔ ∀ x, g x-x ∈ polar B Y := by
  constructor
  · intro h x f m
    have e := evaluate B g x f
    rw [h _ m] at e
    rw [show value B (g x-x) f = value B (g x) f - value B x f from
      map_sub (show B.V →+ ZMod B.p from f) _ _,e,sub_self]
  intro h f m
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  have e := h x f m
  change value B (g x-x) f = 0 at e
  rw [show value B (g x-x) f = value B (g x) f - value B x f from
    map_sub (show B.V →+ ZMod B.p from f) _ _,sub_eq_zero] at e
  exact (evaluate B g x f).trans e.symm

end QIso.FlagFrame

