import Quasigroup.CatalogNode

/-! Combine the graph, phase and child readers without multiplying list sizes. The number of distinct questions fits in the size of the original formula. -/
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
open Shared (Data datum rel allowance)
variable {U V : Block.{a}} {X : Type u} {Y : Type v}
    {f : Move s t → X} {l : Move s t → Y}

theorem Reads.map (h : Reads G F k n f) (u : X → Y) (a : ∀ e, u (f e) = l e) :
    Reads G F k n l := by
  obtain ⟨P,b,v⟩ := h
  exact ⟨P.change (some ∘ u),b,v.change _ (fun e => congrArg some (a e))⟩

theorem Reads.pair (h : Reads G F k n f) (u : Reads G F k m l) :
    Reads G F k (n+m) (fun e => (f e,l e)) := by
  obtain ⟨P,b,v⟩ := h
  obtain ⟨Q,d,w⟩ := u
  exact ⟨P.pair Q,(length _ _).trans (Nat.add_le_add b d),v.pair w⟩

theorem Reads.mono (h : Reads G F k n f) (u : n ≤ m) : Reads G F k m f :=
  let ⟨P,b,v⟩ := h
  ⟨P,b.trans u,v⟩

theorem array [Fintype I] {b : I → ℕ} {f : I → Move s t → X}
    (v : ∀ i, Reads G F k (b i) (f i)) :
    Reads G F k (∑ i, b i) (fun e i => f i e) := by
  unfold Reads at v
  choose P u y using v
  exact ⟨Program.all P,(gather_length (fun i => (P i).pool)).trans
    (sum_le_sum (fun i _ => u i)),all_sound y⟩

theorem assemble_branch {G : Finset (Cell (V::t) → Z)} {F : Cell (U::s) → Z}
    (K : Key (U::s) Z) (g : Fin n → Chart (U::s))
    (A : (i : Fin n) → Formula Z (g i).domain)
    (h : Reads G F k K.k K.push)
    (v : ∀ i, Reads G F k (1 + (A i).cost) (datum (g i) (A i))) :
    Reads G F k (Formula.branch K g A).cost (Formula.branch K g A).push := by
  apply (h.pair (array v)).mono
    (m := (Formula.branch K g A).cost) (by
      rw [Formula.cost,sum_add_distrib]
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
      omega) |>.map (fun p => Shared.unpack p.1 p.2)
  intro e
  cases e
  rfl

theorem read_branch (N : (Cell t → Z) → List (Chart t)) (e₀ : Move s t)
    (g : Chart s) (size : ∀ y, (N y).length ≤ fan T)
    (cover : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) → e.send g ∈ N y)
    {A : Formula Z g.domain}
    (v : Reads (menu G N e₀ g) (Plot.restrict F g)
      (allowance T g.domain.length) A.cost A.push) :
    Reads G F (allowance T s.length) (1+A.cost) (datum g A) := by
  obtain ⟨R,b,h⟩ := v
  exact ⟨_,(branch_size N e₀ g R).trans (Nat.add_le_add_left b _),
    branch_sound N e₀ g size cover R h⟩

end QIso.Catalog

