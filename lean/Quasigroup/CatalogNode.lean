import Quasigroup.CatalogPredict

/-! The key reader works together with the independent lists of possible graph images. The predicted colors coincide by distance rigidity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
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
    (len : s.length ≤ T) (cap : G.card ≤ 2^prefixBits T)
    (u : Restriction.Regular G F e₀ n W d η ζ)
include ρ q base sq len cap u

theorem node :
    ∃ (K : Key s Z) (M : List (Chart s)) (N : (Cell t → Z) → List (Chart t)),
      Distance.FitsKey F n d K ∧ Reads G F (Shared.allowance T s.length) K.k K.push ∧
      M.length ≤ fan T ∧ (∀ y, (N y).length ≤ fan T) ∧
      Plot.Near M K.evaluate F ∧
      ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) →
        (M.map e.send).Perm (N y) := by
  obtain ⟨p,H,A,B,c,b,z,v⟩ := available u
  letI := NeZero.mk sq.ne_zero
  letI : Module (ZMod n) (Cell s) := AddCommGroup.zmodModule (Panel.kills p b)
  letI : Module (ZMod n) (Cell t) := AddCommGroup.zmodModule (Panel.both e₀ p b)
  have small := Panel.source (fun i => (z i).2) e₀
  have h := q.costs ρ.panel
  have w : 0 < W := lt_of_lt_of_le (by decide) (ρ.panel.bound W q.height)
  have ok : Passed W 1 (panel F (sideLen d)) := by
    by_contra l
    obtain ⟨a,b,r⟩ := q.rational
    exact v (Panel.unbalanced G F id e₀ p h ρ.panel.thin cap len small q.width w
      q.inverse q.price r q.top q.height ρ.panel.middle c (fun i => (z i).1)
      (decision.mpr l))
  obtain ⟨K,f,m⟩ := predict p h cap len small q c base sq v ok w
  obtain ⟨L,M,N,a,l,y,x,o⟩ := one ρ q base sq len cap u
  have eq := Distance.rigid (ρ.enough T q.ceiling) (w.trans_le q.width) base sq
    (Panel.kills p b) (Distance.near f) (Distance.near a)
  rw [← eq] at x
  exact ⟨K,M,N,f,m,l,y,x,o⟩

end QIso.Catalog

