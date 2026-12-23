import Quasigroup.SharedFibres

/-! Obtain small lists for any prescribed combination and for the evaluation of a tuple. The individual lists need not be matched sets or even have equal sizes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Numbering Numbering.Paper Cluster
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}

def result (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V) (L : X →+ Y) (e : Ω) :=
  act (a e) (b e) L

def Sync (D : J → Ω → Prop) (k : ℕ) (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
    (e t : Ω) :=
  ∀ L, Narrow D k (result a b L) → result a b L e = result a b L t

theorem lifts (u : ∀ i, Narrow D k (result a b (F i))) (j : J) :
    Few (D j) ((2^k)^n) (fun e => move (a e) (b e) F) := by
  have y := Few.pi (R := D j) (F := fun i => result a b (F i)) (fun i => u i j)
  rw [Fintype.card_fin] at y
  exact y

variable [Fintype U]

theorem low (u : Few R m (result a b L)) (w : volume L ≤ n) (x : X) :
    Few R (m*n) (fun e => b e (L x)) := by
  apply u.lift
  intro M
  by_cases v : volume M ≤ n
  · refine ⟨univ.image M,(Cluster.count _).le.trans v,?_⟩
    rintro e ⟨_,z⟩
    rw [← z]
    exact mem_image.mpr ⟨a e x,mem_univ _,Cluster.square _ _ _ _⟩
  refine ⟨∅,Nat.zero_le _,?_⟩
  rintro e ⟨_,rfl⟩
  exact (v (by rw [result,image_size]; exact w)).elim

theorem many (u : ∀ i, Narrow D k (result a b (F i))) (x : X) (j : J) :
    Few (D j) (Fintype.card U*(2^k)^n) (fun e => b e ∘ evals F x) := by
  apply ((Few.bounded (D j) (fun e => a e x)).prod (lifts a b u j)).refine
  intro e t _ _ eq
  have v : a e x = a t x := congrArg Prod.fst eq
  have m : move (a e) (b e) F = move (a t) (b t) F := congrArg Prod.snd eq
  funext i
  change b e (F i x) = b t (F i x)
  rw [← Cluster.square (a e) (b e),← Cluster.square (a t) (b t),v]
  exact DFunLike.congr_fun (congrFun m i) _

variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
omit [Fintype U] in
theorem combine (u : ∀ i, Narrow D k (result a b (F i))) (c : Fin n → ZMod p) (j : J) :
    Few (D j) ((2^k)^n) (result a b (combo (ZMod p) F c)) := by
  have w := (lifts a b u j).map (fun G => combo (ZMod p) G c)
  unfold result
  simp_rw [combo_move]
  exact w

end QIso.Shared

