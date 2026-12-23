import Quasigroup.ThinningInteger

/-! The integer spectrum transports for independently ordered enumerations. A named translation is replayed by its value alone and does not require a matching tie-break. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Fourier Fourier.Score Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p : ℕ}
attribute [local instance] QIso.Interpolate.homEq
variable [Fact p.Prime] (L : List (X →+ ZMod p))

def dualMap (p : ℕ) (e : X ≃+ Y) :=
  Cluster.act e (AddEquiv.refl (ZMod p))

theorem change (e : X ≃+ Y) (v : carries e.toEquiv A B) (M : List (Y →+ ZMod p))
    (u : ∀ y, y ∈ L) (w : ∀ y, y ∈ M) :
    carries (dualMap p e).toEquiv (rows A L) (rows B M) := by
  intro ξ
  have a : B.card = A.card := Nat.cast_injective (R := ℝ) v.size
  have b := (Fintype.card_congr e.toEquiv).symm
  have c (x : X) : mark B (e x) = mark A x := by
    have t : e x ∈ B ↔ x ∈ A := v x
    simp only [mark,t]
  have q (x : X) : (dualMap p e).toEquiv ξ (e x) = ξ x :=
    Cluster.square e (AddEquiv.refl _) ξ x
  simp only [rows,mem_filter,List.mem_toFinset,u,w,true_and,a,b]
  rw [Reindex.same e _ _ c _ _ q]

omit [Fact p.Prime] in
theorem size_change (e : X ≃+ Y) (v : carries e.toEquiv A B) (r : ℕ) (h : X) :
    test B r (e h) = test A r h := by
  have a : B.card = A.card := Nat.cast_injective (R := ℝ) v.size
  have b : (cut B (e h)).card = (cut A h).card :=
    Nat.cast_injective (R := ℝ) (cut_change A e v h).size
  simp only [test,b,a,Fintype.card_congr e.toEquiv]

theorem admitted (e : X ≃+ Y) (v : carries e.toEquiv A B) (M : List (Y →+ ZMod p))
    (u : ∀ y, y ∈ L) (w : ∀ y, y ∈ M) {h : X} {xs : List X}
    (j : chooseShift A L xs = some h) :
    test B (rows B M).card (e h) = true ∧ carries e.toEquiv (cut A h) (cut B (e h)) := by
  have a : (rows B M).card = (rows A L).card :=
    Nat.cast_injective (R := ℝ) (change A L e v M u w).size
  rw [a,size_change A e v]
  exact ⟨List.find?_some j,cut_change A e v h⟩

end QIso.Thinning

