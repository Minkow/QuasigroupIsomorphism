import Quasigroup.RootQuotient

/-! The concrete permutation action on just one root comparison,
factored through the small quotient, with the same graph test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Finset Module
variable (S : Slots N p) [DecidableEq I] (R : Finset I)

namespace Laws
variable (U : Laws N L) [DecidableEq J] (a : ℕ)

def Window (L : Rows (ZMod p) E strip) (R : Finset I) (a : ℕ) :=
  {w : Arrow (L := L) // w.1 ∈ listed L.boundary a R}

def split (L : Rows (ZMod p) E strip) (R : Finset I) (a : ℕ) :
    Window L R a ≃ (↥(listed L.boundary a R) × ZMod p) where
  toFun w := (⟨w.val.1,w.property⟩,w.val.2)
  invFun w := ⟨(w.1.val,w.2),w.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq I] [DecidableEq J] in
theorem positions : Nat.card (Window L R a) = (listed L.boundary a R).ncard * p := by
  rw [Nat.card_congr (split L R a),Nat.card_prod,Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card,ZMod.card]

theorem inside (g : S.stabilizer R) {w : Arrow (L := L)}
    (h : w.1 ∈ listed L.boundary a R) : (U.position g.val w).1 ∈ listed L.boundary a R := by
  obtain ⟨l,t⟩ := w
  rw [U.formula]
  have e := U.images S g.val a R
  rw [show R.image (S.back g.val) = R from g.property] at e
  exact e.le (Set.mem_image_of_mem _ h)

def windowPerm : S.stabilizer R →* Equiv.Perm (Window L R a) where
  toFun g := {
    toFun := fun w => ⟨_,U.inside S R a g w.property⟩
    invFun := fun w => ⟨_,U.inside S R a g⁻¹ w.property⟩
    left_inv := fun w => Subtype.ext (by
      change U.position g.val⁻¹ (U.position g.val w.val) = w.val
      rw [map_inv,Equiv.Perm.inv_apply_self])
    right_inv := fun w => Subtype.ext (by
      change U.position g.val (U.position g.val⁻¹ w.val) = w.val
      rw [map_inv,Equiv.Perm.apply_inv_self]) }
  map_one' := Equiv.ext fun w => Subtype.ext (by
    change U.position 1 w.val = w.val
    rw [map_one]; rfl)
  map_mul' g h := Equiv.ext fun w => Subtype.ext (by
    change U.position (g.val*h.val) w.val = U.position g.val (U.position h.val w.val)
    rw [map_mul]; rfl)

def onQuotient : S.Over R →* Equiv.Perm (Window L R a) :=
  QuotientGroup.lift (S.hidden R) (U.windowPerm S R a) (by
    rintro _ ⟨z,hz,rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    rintro ⟨⟨l,t⟩,hl⟩
    exact Subtype.ext (U.ignores z R (fun i hi => congrFun hz ⟨i,hi⟩) a hl t))

def paint (L : Rows (ZMod p) E strip) (a : ℕ) (R : Finset I) (y : Space L.D) :=
  {w : Window L R a | w.val.2 = w.val.1 y}

omit [DecidableEq I] [DecidableEq J] in
theorem paint_image (v : Space L.D) :
    Subtype.val '' paint L a R v = marked L a R v := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,h,rfl⟩
    exact ⟨w.property,h⟩
  rintro w ⟨hl,e⟩
  exact ⟨⟨w,hl⟩,e,rfl⟩

theorem comparison (g : S.stabilizer R) (v w : Space L.D) :
    U.onQuotient S R a (S.proj R g) '' paint L a R v = paint L a R w ↔
    U.position g.val '' marked L a R v = marked L a R w := by
  rw [← paint_image R a v,← paint_image R a w,
    ← (Set.image_injective.mpr (Subtype.val_injective (p := fun w : Arrow (L := L) =>
      w.1 ∈ listed L.boundary a R))).eq_iff,Set.image_image,Set.image_image]
  rfl

end Laws
end QIso.Glue.Active
