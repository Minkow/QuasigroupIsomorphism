import Quasigroup.CatalogScalars

/-! The pool for a phase register uses only the target group of forms. A source padding zero is free, even if no zero phase scored highly. -/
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

def polars (L : AddSubgroup (Form (Cell t))) (k : ℕ) : Finset (Request t) :=
  if Fintype.card L ≤ 2^k then univ.image (fun v : L => Sum.inr v.val) else ∅

theorem polar_size (L : AddSubgroup (Form (Cell t))) : (polars L k).card ≤ 2^k := by
  unfold polars
  split
  next h => exact card_image_le.trans (by simpa using h)
  simp

theorem polar_in {L : AddSubgroup (Form (Cell t))} (a : Fintype.card L ≤ 2^k)
    {B : Form (Cell t)} (m : B ∈ L) : Sum.inr B ∈ polars L k := by
  rw [polars,if_pos a]
  exact mem_image.mpr ⟨⟨B,m⟩,mem_univ _,rfl⟩

def phase (k n : ℕ) [NeZero n] [Module (ZMod n) (Cell t)] (B : Form (Cell s)) :
    Reader Z s t (Cell t → ZMod n) where
  pool := ⟨{.inr B},fun y _ => polars (N y) k⟩
  read y a := lookupPhase c n (N y) (Palette.encode F ∘ y)
    (threshold d) k (a (.inr B))

include h b z u in
theorem phase_sound {v : Predictor.Pair n (Cell s)} (a : v ∈ Ratings n M c) :
    Sound (rel G F) answer k (phase N c k n v.2) (fun e => v.1 ∘ e.act.symm) := by
  constructor
  · intro y x m
    obtain rfl := mem_singleton.mp m
    refine ⟨polar_size _,?_⟩
    intro e r
    exact polar_in ((Fintype.card_congr (h y e r).maps).le.trans b)
      (((h y e r).reverse _).mpr a.1.1)
  intro y e l r i
  have t : l (.inr v.2) = .inr (Assembly.castForm e.act v.2) :=
    i _ (mem_singleton_self _)
  simp only [phase,t]
  exact found_phase c (h y e r) (fun x => congrArg (Palette.encode F) (r.2 x)) z b u a

def register (k : ℕ) (a : Option (Ratings n M c)) : Reader Z s t (Cell t → ZMod n) :=
  match a with
  | none => .pure 0
  | some w => phase N c k n w.val.2

omit [Module (ZMod n) (Cell s)] in
theorem register_cost (a : Option (Ratings n M c)) :
    (register N c k a).pool.asks.card ≤ 1 := by
  cases a
  · exact Nat.zero_le _
  · exact (card_singleton _).le

include h b z u in
theorem register_sound (a : Option (Ratings n M c)) :
    Sound (rel G F) answer k (register N c k a) (fun e => (entry _ a).1 ∘ e.act.symm) := by
  cases a with
  | none => exact pure_sound _
  | some w => exact phase_sound N c h b z u w.property

end QIso.Catalog

