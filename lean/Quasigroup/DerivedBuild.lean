import Quasigroup.DerivedLayer

/-! Use ambient conjugation throughout the descending computation
of the generators. Store the same subgroups in ascending order
for the translation reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

open Short Shifts Shifts.Board
variable {P : Finset ℕ} {d : ℕ} {V : List G} (cap : Cap P d)

variable [Finite G] (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
    (S : List G) (full : groupOf S = ⊤) (b : ℕ) (room : Nat.card G < 2^(b+1))

def chain (t : ℕ) {H : Subgroup G} [H.Normal] (U : List G) (gen : groupOf U = H)
    (power : ∀ g ∈ H, g^common P d = 1) :
    Series (P.card*d) (derived H t) H t :=
  match t with
  | 0 => .stop
  | t+1 => by
    haveI : (groupOf U).Normal := gen.symm ▸ (inferInstance : H.Normal)
    have h : groupOf (NormalList.derive member S b U) = ⁅H,H⁆ := by
      rw [(NormalList.step ok full room U).1,gen]
    have p : ∀ g ∈ ⁅H,H⁆, g^common P d = 1 :=
      fun g m => power g (commutator_le_self H m)
    rw [shift]
    exact snoc (chain t _ h p) (layer cap U gen power)

def series [T.Normal] (U : List G) (gen : groupOf U = T) {t : ℕ}
    (ends : derived T t = ⊥) (power : ∀ g ∈ T, g^common P d = 1) :
    Series (P.card*d) ⊥ T t := by
  have k := chain cap member ok S full b room t (select member U)
    ((generates ok U).trans gen) power
  rwa [ends] at k

end QIso.Separation
