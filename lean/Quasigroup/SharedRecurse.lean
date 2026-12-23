import Quasigroup.SharedCompatible

/-! Build an exact formula simultaneously for all genuine moves. A single code at the root will determine both the charts and all phase labels throughout its expansion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
open Restriction Forecast
variable (ρ : GraphCover.Room d) (q : Panel.Range W T d η ζ)
    (base : n ≤ 2^T) (sq : Squarefree n)
    (len : s.length ≤ T) (cap : Safe T s.length G.card)
    (u : Restriction.Regular G F e₀ n W d η ζ)
include ρ q base sq len cap u

theorem recurse : Tree G F e₀ T n d := by
  suffices ∀ b : ℕ, s.length ≤ b → Tree G F e₀ T n d from this T len
  intro b h
  induction b generalizing s t with
  | zero =>
    cases s with
    | nil => exact leaf G F e₀
    | cons _ _ => simp at h
  | succ b ih =>
    cases s with
    | nil => exact leaf G F e₀
    | cons B s =>
      obtain ⟨K,M,N,y,f,z,a,v,m⟩ := node ρ q base sq len (current cap) u
      have c (i : Fin M.length) : Tree (menu G N e₀ (M.get i)) (Plot.restrict F (M.get i))
          (project e₀ e₀ (M.get i)) T n d := by
        let g := M.get i
        have j := g.lower
        have r := inherit_regular G N e₀ g u (M.get_mem i) m
        exact ih (by omega : g.domain.length ≤ T) (smaller g cap (menu_cap G N e₀ g a))
          r (by omega : g.domain.length ≤ b)
      unfold Tree at c
      choose U hU uU jU using c
      have w : Plot.Near (List.ofFn M.get) K.evaluate F := by rw [List.ofFn_get]; exact v
      refine ⟨.branch K M.get U,.branch w hU,⟨z,y.1,y.2.1.le,uU⟩,?_⟩
      intro Y e e' t t' p
      apply branch_eq (f Y e e' t t' p)
      intro i
      apply together N a _ (jU i) t t' p
      intro y h d r
      exact (m y h d r).mem_iff.mp (List.mem_map.mpr ⟨_,M.get_mem i,rfl⟩)

end QIso.Shared

