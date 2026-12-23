import Quasigroup.CatalogLift
import Quasigroup.CatalogPick

/-! Recover a transported graph explicitly. The matrix alone needs the deleted position as a tag when trivial axes are allowed. -/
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
open Shared (rel allowance per)
variable (N : (Cell t → Z) → List (Chart t)) (e₀ : Move s t) (g : Chart s)
    (size : ∀ y, (N y).length ≤ fan T)
    (cover : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) → e.send g ∈ N y)

open Shared (projector)

def place : {s : Shape.{a}} → Chart s → ℕ
  | _, .last _ => 0
  | _, .old c => place c + 1

theorem place_at (e : Move s t) (g : Chart s) : place (e.send g) = place g := by
  induction e with
  | nil => cases g
  | cons c e ih =>
    cases g with
    | last L => rfl
    | old g => exact congrArg Nat.succ (ih g)

theorem identical (g h : Chart t) (u : place g = place h)
    (w : projector g = projector h) : g = h := by
  induction g with
  | @last t C L =>
    cases h with
    | last M =>
      apply congrArg (Chart.last (B := C))
      ext x
      exact congrArg (fun y => (along t C y).2) (DFunLike.congr_fun w (join x 0))
    | old h => simp [place] at u
  | @old t C g ih =>
    cases h with
    | last M => simp [place] at u
    | old h =>
      apply congrArg (Chart.old (B := C))
      apply ih h (Nat.succ.inj u)
      ext x
      exact congrArg (init C t) (DFunLike.congr_fun w (join x 0))

def tag (g : Chart s) : Request s := .inl (projector g)

theorem tag_at (e : Move s t) (g : Chart s) : tag (e.send g) = answer e (tag g) :=
  congrArg Sum.inl (Shared.projector_move e g)

def graph : Reader Z s t (Chart t) where
  pool := ⟨{tag g},fun y _ => (N y).toFinset.image tag⟩
  read y a := pick (N y).toFinset fun c => place c = place g ∧ tag c = a (tag g)

theorem graph_size : (graph N g).pool.asks.card = 1 := card_singleton _

include size cover in
theorem graph_sound :
    Sound (rel G F) answer (allowance T s.length) (graph N g) (fun e => e.send g) := by
  constructor
  · intro y x m
    obtain rfl := mem_singleton.mp m
    refine ⟨card_image_le.trans ((List.toFinset_card_le _).trans ((size y).trans ?_)),?_⟩
    · rw [Shared.down g]
      exact Shared.fan_budget.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    intro e h
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (cover y h.1 e h.2),tag_at e g⟩
  intro y e a h z
  have eq := (tag_at e g).trans (z _ (mem_singleton_self _)).symm
  apply found (List.mem_toFinset.mpr (cover y h.1 e h.2)) ⟨place_at e g,eq⟩
  intro c _ u
  exact identical _ _ (u.1.trans (place_at e g).symm) (Sum.inl.inj (u.2.trans eq.symm))

end QIso.Catalog

