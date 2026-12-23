import Quasigroup.CatalogChart

/-! Read the target graph first, then the child corresponding to that target restriction. All matrix questions in both steps were fixed beforehand. -/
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
open Shared (Data datum)
variable (R : Reader Z g.domain (e₀.send g).domain (Formula Z (e₀.send g).domain))

def store (c : Chart t) (h : c.domain = t') (B : Formula Z t') : Data Z t :=
  ⟨c,h.symm ▸ B⟩

theorem store_push (c : Chart t) (h : c.domain = t') (A : Formula Z s)
    (e : Move s c.domain) :
    store c h (A.push (rebase h e)) = ⟨c,A.push e⟩ := by
  cases h
  rfl

def receive (y : Cell t → Z) (a : Request s → Request t) (c : Chart t) :
    Option (Data Z t) :=
  if h : c.domain = (e₀.send g).domain then
    (R.read (retype h (Plot.restrict y c)) (reduce e₀ g a)).map (store c h)
  else none

def branch : Reader Z s t (Data Z t) where
  pool := append (graph N g).pool (lift N e₀ g R.pool)
  read y a := ((graph N g).read y a).bind (receive e₀ g R y a)

theorem branch_size :
    (branch N e₀ g R).pool.asks.card ≤ 1 + R.pool.asks.card := by
  refine (length _ _).trans ?_
  rw [graph_size]
  exact Nat.add_le_add_left (lift_length N e₀ g R.pool) _

include size cover in
theorem branch_sound {A : Formula Z g.domain}
    (v : Sound (rel (menu G N e₀ g) (Plot.restrict F g))
      answer (allowance T g.domain.length) R A.push) :
    Sound (rel G F) answer (allowance T s.length) (branch N e₀ g R) (datum g A) := by
  have w := graph_sound N g size cover
  refine ⟨together w.1 (lift_good N e₀ g size cover _ v.1),?_⟩
  intro y e a m z
  obtain ⟨u,j⟩ := both.mp z
  have d := lower N e₀ g R.pool j
  obtain ⟨h,f⟩ := fixed e₀ e g
  obtain ⟨_,l⟩ := restriction e₀ e g m.2
  have c : retype h (Plot.restrict y (e.send g)) ∈ menu G N e₀ g := by
    refine mem_biUnion.mpr ⟨y,m.1,mem_biUnion.mpr
      ⟨_,List.mem_toFinset.mpr (cover y m.1 e m.2),?_⟩⟩
    rw [rowPool,dif_pos h]
    exact mem_singleton_self _
  have b := v.2 _ _ _ ⟨c,l⟩ d
  simp only [branch,w.2 y e a m u,Option.bind_some,receive,dif_pos h,b,Option.map_some]
  rw [← f,store_push]
  rfl

end QIso.Catalog

