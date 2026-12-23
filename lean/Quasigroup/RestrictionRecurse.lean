import Quasigroup.RestrictionOne
import Quasigroup.RestrictionMenu
import Quasigroup.RestrictionCost
import Quasigroup.PlotAssemble

/-! Induction on the number of remaining slots, with a single initial bound for the entire path of target candidates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}
variable {G : Finset (Cell t → Z)} {F : Cell s → Z} {e₀ : Move s t}
variable (ρ : GraphCover.Room d) (q : Panel.Range W T d η ζ)
    (base : n ≤ 2^T) (sq : Squarefree n)
include ρ q base sq

theorem recurse (len : s.length ≤ T) (cap : Safe T s.length G.card)
    (u : Regular G F e₀ n W d η ζ) :
    Formula.Representable (fan T) (budget d+1) n F := by
  suffices ∀ b : ℕ, s.length ≤ b → Formula.Representable (fan T) (budget d+1) n F from
    this T len
  intro b h
  induction b generalizing s t with
  | zero =>
    cases s with
    | nil => exact Formula.base _
    | cons _ _ => simp at h
  | succ b ih =>
    cases s with
    | nil => exact Formula.base _
    | cons B s =>
      obtain ⟨K,M,N,y,z,a,v,e⟩ := one ρ q base sq len (current cap) u
      have c (i : Fin M.length) : Formula.Representable (fan T) (budget d+1) n
          (Plot.restrict F (M.get i)) := by
        let g := M.get i
        have m := g.lower
        have r := inherit_regular G N e₀ g u (M.get_mem i) e
        exact ih (by omega : g.domain.length ≤ T) (smaller g cap (menu_cap G N e₀ g a))
          r (by omega : g.domain.length ≤ b)
      choose U hU uU using c
      have w : Plot.Near (List.ofFn M.get) K.evaluate F := by rw [List.ofFn_get]; exact v
      exact ⟨.branch K M.get U,.branch w hU,z,y.1,y.2.1.le,uU⟩

end QIso.Restriction

