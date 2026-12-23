import Quasigroup.PaletteMove

/-! A failed unary test names exactly one coordinate for every previous restriction. Count all images of those names, regardless of which previous guesses are valid. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}

def Small (s : Shape.{u}) (d : ℕ) := ∀ B ∈ s, Fintype.card B.V ≤ 2^d

theorem axis_size (p : Focus s) (a : Small s d) : Fintype.card p.axis.V ≤ 2^d :=
  a _ p.inside

theorem cells (a : Small s d) : Fintype.card (Cell s) ≤ 2^(d*s.length) := by
  induction s with
  | nil => simp [Cell]
  | cons B s ih =>
    rw [Fintype.card_congr (along s B).toEquiv,Fintype.card_prod,List.length_cons,
      Nat.mul_succ,pow_add]
    exact Nat.mul_le_mul (ih (fun C v => a C (List.mem_cons_of_mem _ v))) (a B List.mem_cons_self)

theorem labels_count (p : Focus s) (a : Small s d) :
    Fintype.card p.Names ≤ 2^(d*p.depth) := by
  induction p with
  | here => simp [Focus.Names,Focus.depth]
  | @next B s p ih =>
    change Fintype.card (B.V × p.Names) ≤ 2^(d*(p.depth+1))
    rw [Fintype.card_prod,Nat.mul_succ,pow_add,mul_comm (2^(d*p.depth))]
    exact Nat.mul_le_mul (a B List.mem_cons_self)
      (ih fun C v => a C (List.mem_cons_of_mem _ v))

namespace Focus
variable {J : Type i} (p : Focus s) (H : Finset J)

def casesFor := H ×ˢ (univ : Finset p.Names)

theorem bound (a : Small s d) (c : H.card ≤ 2^(d*l)) :
    (p.casesFor H).card ≤ 2^(d*(l+p.depth)) := by
  rw [casesFor,card_product,card_univ,Nat.left_distrib,pow_add]
  exact Nat.mul_le_mul c (labels_count p a)

def rebase (e : Move s t) (q : Focus t) (v : p.send e = q) : p.axis.V ≃+ q.axis.V :=
  v ▸ p.linear e

theorem preserves (e : Move s t) (q : Focus t) (v : p.send e = q)
    (f : Cell s → Y) (g : Cell t → Y) (h : ∀ x, g (e.act x) = f x)
    (x : p.Names) (D : Finset (Finset Y)) :
    ∃ u : q.Names, Energy.carries (p.rebase e q v).toEquiv (p.read f x D) (q.read g u D) := by
  subst q
  exact ⟨_,p.change e f g h x D⟩

theorem replay (e₀ : Move s t) (a : Small t d) (c : H.card ≤ 2^(d*l))
    (f : Cell s → Y) (g : J → Cell t → Y) (x : p.Names) (D : Finset (Finset Y)) :
    let q := p.send e₀
    (q.casesFor H).card ≤ 2^(d*(l+p.depth)) ∧
    ∀ j ∈ H, ∀ e : Move s t, (∀ x, g j (e.act x) = f x) →
      ∃ z ∈ q.casesFor H, z.1 = j ∧ Energy.carries
        (p.rebase e q (p.unique e e₀)).toEquiv (p.read f x D) (q.read (g z.1) z.2 D) := by
  refine ⟨?_,?_⟩
  · simpa only [same_depth] using (p.send e₀).bound H a c
  intro j u e m
  obtain ⟨v,w⟩ := p.preserves e _ (p.unique e e₀) f (g j) m x D
  exact ⟨(j,v),mem_product.mpr ⟨u,mem_univ _⟩,rfl,w⟩

end Focus

end QIso.Palette

