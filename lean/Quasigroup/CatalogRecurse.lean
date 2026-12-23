import Quasigroup.CatalogAssemble

/-! Produce a decoder for the entire formula, including all transported graph coefficients and scalar entries. No guess is made between two recursive calls. -/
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
open Forecast

def Tree (G : Finset (Cell t → Z)) (F : Cell s → Z) (T n d : ℕ) :=
  ∃ A : Formula Z s, A.Valid F ∧ A.Budget (fan T) (budget d+1) n ∧
    Reads G F (allowance T s.length) A.cost A.push

theorem leaf {G : Finset (Cell t → Z)} {F : Cell [] → Z} (e₀ : Move [] t) :
    Tree G F T n d := by
  cases e₀
  refine ⟨.constant (F 0),.constant,trivial,.pure (.constant (F 0)),Nat.zero_le _,
    empty_good,?_⟩
  intro y e a _ _
  cases e
  rfl

theorem join_tree {F : Cell (U::s) → Z} (e₀ : Move (U::s) t)
    (K : Key (U::s) Z) (g : Fin r → Chart (U::s))
    (A : (i : Fin r) → Formula Z (g i).domain)
    (h : Reads G F k K.k K.push)
    (v : ∀ i, Reads G F k (1 + (A i).cost) (datum (g i) (A i))) :
    Reads G F k (Formula.branch K g A).cost (Formula.branch K g A).push := by
  cases e₀
  exact assemble_branch K g A h v

variable (ρ : GraphCover.Room d) (q : Panel.Range W T d η ζ)
    (base : n ≤ 2^T) (sq : Squarefree n)
    (len : s.length ≤ T) (cap : Safe T s.length G.card)
    (u : Restriction.Regular G F e₀ n W d η ζ)
include ρ q base sq len cap u

theorem recurse : Tree G F T n d := by
  suffices ∀ b : ℕ, s.length ≤ b → Tree G F T n d from this T len
  intro b h
  induction b generalizing s t with
  | zero =>
    cases s with
    | nil => exact leaf e₀
    | cons _ _ => simp at h
  | succ b ih =>
    cases s with
    | nil => exact leaf e₀
    | cons B s =>
      obtain ⟨K,M,N,y,f,z,a,v,m⟩ := node ρ q base sq len (current cap) u
      have c (i : Fin M.length) : Tree (menu G N e₀ (M.get i)) (Plot.restrict F (M.get i))
          T n d := by
        let g := M.get i
        have j := g.lower
        have r := inherit_regular G N e₀ g u (M.get_mem i) m
        exact ih (by omega : g.domain.length ≤ T) (smaller g cap (menu_cap G N e₀ g a))
          r (by omega : g.domain.length ≤ b)
      unfold Tree at c
      choose U hU uU jU using c
      have w : Plot.Near (List.ofFn M.get) K.evaluate F := by rw [List.ofFn_get]; exact v
      refine ⟨.branch K M.get U,.branch w hU,⟨z,y.1,y.2.1.le,uU⟩,?_⟩
      apply join_tree e₀ K M.get U f
      intro i
      refine read_branch N e₀ (M.get i) a ?_ (jU i)
      intro y h d r
      exact (m y h d r).mem_iff.mp (List.mem_map.mpr ⟨_,M.get_mem i,rfl⟩)

end QIso.Catalog

