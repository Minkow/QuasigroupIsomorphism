import Quasigroup.ForecastReplay
import Quasigroup.ReindexErrors
import Quasigroup.ClusterFrequent

/-! Retain only additive tables in a short list. This avoids treating a rejected quadratic word as a linear character. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Energy Cluster
variable {X : Type s} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y] {n : ℕ}

def additive (U : Finset (X → ZMod n)) :=
  U.biUnion (fun f => if h : ∀ x y, f (x+y) = f x + f y then
    {AddMonoidHom.mk' f h} else ∅)

theorem add_count (U : Finset (X → ZMod n)) : (additive U).card ≤ U.card := by
  apply (card_biUnion_le_card_mul _ _ 1 ?_).trans_eq (mul_one _)
  intro f _
  split <;> simp

theorem additive_iff {U : Finset (X → ZMod n)} (L : X →+ ZMod n) :
    L ∈ additive U ↔ (⇑L) ∈ U := by
  constructor
  · intro h
    obtain ⟨f,u,v⟩ := mem_biUnion.mp h
    split at v
    · rw [mem_singleton] at v
      rw [v]
      exact u
    exact (notMem_empty _ v).elim
  intro h
  refine mem_biUnion.mpr ⟨_,h,?_⟩
  rw [dif_pos (fun x y => map_add L x y),mem_singleton]
  exact AddMonoidHom.ext fun _ => rfl

theorem additive_move {m : ℕ} (a : X ≃+ Y) (b : ZMod n ≃+ ZMod m)
    {U : Finset (X → ZMod n)} {V : Finset (Y → ZMod m)}
    (e : ∀ L : X →+ ZMod n, (⇑L) ∈ U ↔ (⇑(act a b L)) ∈ V) :
    Paired a b (additive U) (additive V) := by
  intro L
  rw [additive_iff,additive_iff]
  exact e L

end QIso.Forecast

