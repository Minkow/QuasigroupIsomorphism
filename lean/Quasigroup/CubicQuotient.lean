import Quasigroup.CrossDescent

/-! Pass words in the differences through an additive quotient.
Vanishing on both parts annihilates the square of the word. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

variable {I : Type w} {s : I → G} {t : Fin 3 → G} {ρ : Rep G M} {q d : ℕ}

def quotientMap (h : Stable ρ U) : G →* End (M ⧸ U) where
  toFun g := QuotientAddGroup.map U U (act ρ g) (fun {_} m => h g _ m)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y => rw [QuotientAddGroup.map_mk,map_one]; rfl
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [QuotientAddGroup.map_mk,act_mul,AddMonoid.End.coe_mul,Function.comp_apply,
        QuotientAddGroup.map_mk,QuotientAddGroup.map_mk]

def quotientRep (h : Stable ρ U) : Rep G (M ⧸ U) := (quotientMap h).toHomUnits

theorem quotient_act (h : Stable ρ U) (g : G) (x : M) :
    act (quotientRep h) g (QuotientAddGroup.mk' U x) =
      QuotientAddGroup.mk' U (act ρ g x) := rfl

theorem word_quotient (h : Stable ρ U) (s : I → G) (L : List I) (x : M) :
    word (quotientRep h) s L (QuotientAddGroup.mk' U x) =
      QuotientAddGroup.mk' U (word ρ s L x) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    let y := word (quotientRep h) s L (QuotientAddGroup.mk' U x)
    change act (quotientRep h) (s i) y - y =
      QuotientAddGroup.mk' U (act ρ (s i) (word ρ s L x) - word ρ s L x)
    dsimp only [y]
    rw [ih,quotient_act,map_sub]

theorem square_word (h : Stable ρ U) {L : List I}
    (a : word (part h) s L = 0) (b : word (quotientRep h) s L = 0) :
    word ρ s L * word ρ s L = 0 := by
  apply AddMonoidHom.ext
  intro x
  have e : word ρ s L x ∈ U := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [←QuotientAddGroup.mk'_apply,←word_quotient h,b]
    rfl
  have t := word_part (s := s) h L ⟨_,e⟩
  rw [a] at t
  exact t.symm

end QIso.Cross
