import Quasigroup.CatalogProject
import Quasigroup.CatalogPrices

/-! Recover an arbitrary requested block by searching the short coefficient vector. Distinct representations give the same value on a true tuple of images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Numbering Numbering.Paper Cluster
open Shared (result)
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
  (P : Pool J (X →+ Y) (U →+ V)) (j : J)

def recombine (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    (F : Fin n → X →+ Y) (y : Fin n → U →+ V) (L : X →+ Y) : U →+ V :=
  match pick univ (fun v : Fin n → ZMod p => L = combo (ZMod p) F v) with
  | some v => combo (ZMod p) y v
  | none => 0

theorem reconstitute (e : Ω) (l : ∃ v, L = combo (ZMod p) F v) :
    recombine p F (move (a e) (b e) F) L = act (a e) (b e) L := by
  obtain ⟨v,h⟩ := l
  obtain ⟨w,m,c⟩ := succeeds (P := fun v => L = combo (ZMod p) F v) (mem_univ v) h
  simp only [recombine,m]
  rw [c,combo_move]

def tuples (F : Fin n → X →+ Y) :=
  Fintype.piFinset (fun i => P.offer j (F i))

variable (v : Good D (fun e L => act (a e) (b e) L) k P)
    (z : ∀ i, F i ∈ P.asks)
include v z

omit [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V] in
theorem tuple_price : (tuples P j F).card ≤ 2^(k*n) := by
  rw [tuples,Fintype.card_piFinset,pow_mul]
  exact (prod_le_prod' (fun i _ => (v j _ (z i)).1)).trans_eq (by simp)

omit [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V] in
theorem tuple_hit {e : Ω} (h : D j e) : move (a e) (b e) F ∈ tuples P j F :=
  Fintype.mem_piFinset.mpr (fun i => (v j _ (z i)).2 e h)

theorem reconstruct (span : ∀ L ∈ P.asks, ∃ w, L = combo (ZMod p) F w) :
    Runs (D j) (k*n) ((Trials.trials (tuples P j F)).change (recombine p F))
      (fun e x => Agrees P x (act (a e) (b e))) := by
  refine ⟨?_,fun e h => ?_⟩
  · rw [Trials.change_count,Trials.trials_count]
    exact tuple_price a b P j v z
  exact ⟨⟨_,tuple_hit a b P j v z h⟩,fun L m => reconstitute a b e (span L m)⟩

end QIso.Catalog

