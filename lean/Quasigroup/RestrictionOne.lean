import Quasigroup.RestrictionSource

/-! A predict-and-restrict step with truncated target lists. Only a target actually hit by a move has to pass the length bound. -/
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

theorem one (len : s.length ≤ T) (cap : G.card ≤ 2^prefixBits T)
    (u : Regular G F e₀ n W d η ζ) :
    ∃ (K : Key s Z) (M : List (Chart s)) (N : (Cell t → Z) → List (Chart t)),
      Distance.FitsKey F n d K ∧ M.length ≤ fan T ∧ (∀ y, (N y).length ≤ fan T) ∧
      Plot.Near M K.evaluate F ∧
      ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) →
        (M.map e.send).Perm (N y) := by
  obtain ⟨p,h,A,B,c,b,w,v⟩ := available u
  letI := NeZero.mk sq.ne_zero
  letI : Module (ZMod n) (Cell s) := AddCommGroup.zmodModule (Panel.kills p b)
  letI : Module (ZMod n) (Cell t) := AddCommGroup.zmodModule (Panel.both e₀ p b)
  obtain ⟨⟨K,a,r⟩,o,_,y⟩ := exact_table G F id e₀ p ρ q cap len w c b base sq v
  let M := (plan F p n W T d).names
  let N (m : Cell t → Z) := (plan m (labels e₀ p) n W T d).names
  have z : M.length ≤ fan T := o.cost.trans (Nat.mul_le_mul_right _ len)
  refine ⟨K,M,fun m => (N m).take (fan T),a,z,fun m => ?_,?_,?_⟩
  · exact List.length_take_le _ _
  · rw [r]
    exact o.covers
  intro m i e same
  have l : (M.map e.send).Perm (N m) := (y m i e same).1
  change (M.map e.send).Perm ((N m).take (fan T))
  rw [List.take_of_length_le (show (N m).length ≤ fan T by
    rw [← l.length_eq,List.length_map]
    exact z)]
  exact l

end QIso.Restriction

