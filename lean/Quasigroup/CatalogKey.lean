import Quasigroup.CatalogPhase

/-! Reuse the source dictionary verbatim. The reader checks that the supplied scalar coordinates have biadditive defect before making a key. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Palette Predictor Score Forecast
open Shared (Moves Ratings rel)
variable [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
   {M : AddSubgroup (Form (Cell s))} (N : (Cell t → Z) → AddSubgroup (Form (Cell t)))
   (c : Palette.Code F d) (h : Moves G F M N) (b : Fintype.card M ≤ 2^k)
   (z : Predictor.Regular n M) (u : Clean (Ratings n M c) (slots M))

def Reads (G : Finset (Cell t → Z)) (F : Cell s → Z) (k l : ℕ)
    {X : Type c} (f : Move s t → X) :=
  ∃ R : Reader Z s t X, R.pool.asks.card ≤ l ∧ Sound (rel G F) answer k R f

def assemble (K : Key s Z) (q : Fin K.k → Cell t → ZMod K.m) : Option (Key t Z) :=
  if h : ∀ i x y z, defect (q i) (x+y) z = defect (q i) x z + defect (q i) y z then
    some ⟨K.m,K.positive,K.k,q,h,K.lookup⟩
  else none

theorem assemble_at (K : Key s Z) (e : Move s t) :
    assemble K (fun i => K.q i ∘ e.act.symm) = some (K.push e) := by
  unfold assemble
  split
  · rfl
  next h => exact (h (K.push e).linear).elim

theorem read_key (K : Key s Z) (R : Fin K.k → Reader Z s t (Cell t → ZMod K.m))
    (v : ∀ i, (R i).pool.asks.card ≤ 1)
    (l : ∀ i, Sound (rel G F) answer k (R i) (fun e => K.q i ∘ e.act.symm)) :
    Reads G F k K.k K.push := by
  refine ⟨(Program.all R).change (assemble K),?_,(all_sound l).change _ (assemble_at K)⟩
  refine (gather_length (fun i => (R i).pool)).trans ?_
  exact (sum_le_sum (fun i _ => v i)).trans_eq (by simp)

include h b z in
theorem key {Γ : Set (Predictor.Pair n (Cell s))} (eq : Γ = Ratings n M c)
    (valid' : Γ ⊆ valid n M) (u : Clean Γ (slots M)) (B : Fin r → Option Γ)
    (L : (Fin r → ZMod n) → Alphabet F) :
    Reads G F k r (restoreKey F (Key.build valid' B L)).push := by
  subst Γ
  exact read_key (restoreKey F (Key.build valid' B L)) (fun i => register (n := n) (M := M) N c k (B i))
    (fun i => register_cost (n := n) (k := k) N c (B i)) (fun i => register_sound N c h b z u (B i))

end QIso.Catalog

