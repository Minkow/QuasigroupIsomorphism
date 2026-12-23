import Quasigroup.SummandOptions
import Quasigroup.ThinningLists

/-! Enumerate the entire menu of target tuples for every prefix, the named shifts and the row and column images. Only the first summand in each recorded sum is listed. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {D : ℝ} {m : ℕ} {C E : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B E)
variable (xs : List X) (all : ∀ x, x ∈ xs)
variable [Fact p.Prime] [Module (ZMod p) X]
variable [Module (ZMod p) Y] {n : ℕ}
variable {J : Type w} (H : Finset J) (U : J → Finset Y)
  {η : ℝ}

def menu (Y : Type v) [Fintype Y] (j r : ℕ) :=
  H ×ˢ (univ : Finset ((Fin j → Y) × Board (Fin r) Y))

def offers (p : ℕ) [Fact p.Prime] [Module (ZMod p) Y] (s j r n : ℕ) :=
  (menu H Y j r).biUnion (fun z =>
    candidates (U z.1) (sumsAt (U z.1) K s) K (List.ofFn z.2.1) p n z.2.2)

omit [AddCommGroup Y] [DecidableEq Y] [Fact p.Prime] [Module (ZMod p) Y] in
theorem menu_size (u : H.card ≤ 2^(d*l)) (q : Fintype.card Y ≤ 2^d) :
    (menu H Y j r).card ≤ 2^(d*(l+j+2*r)) := by
  simp only [menu,card_product,card_univ,Board,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [← pow_add,← pow_add,show d*(l+j+2*r)=d*l+d*(j+(r+r)) by ring,pow_add 2,pow_mul 2 d (j+(r+r))]
  exact Nat.mul_le_mul u (Nat.pow_le_pow_left q _)

theorem offers_count (u : H.card ≤ 2^(d*l)) (q : Fintype.card Y ≤ 2^d) :
    (offers K H U p s j r n).card ≤ 2^(d*(l+j+2*r))*n^(r^2) := by
  exact (card_biUnion_le_card_mul _ _ _ (fun z _ => length_bound _ _ _ _ _)).trans
    (Nat.mul_le_mul_right _ (menu_size H u q))

theorem offers_free {x : Fin (r^2) → Y} (v : x ∈ offers K H U p s j r n) :
    LinearIndependent (ZMod p) x := by
  obtain ⟨z,_,y⟩ := mem_biUnion.mp v
  exact free _ _ _ _ y

theorem offers_hit {w : Board (Fin r) X}
    (u : Limited A (sumsAt A K s) K m)
    (z : Wins A (sumsAt A K s) K L xs p w)
    (e : X ≃+ Y) (c : Thinning.Related H A U e) :
    e ∘ chosen A (sumsAt A K s) K L xs w ∈ offers K H U p s L.length r (2^L.length*m) := by
  obtain ⟨i,a,b⟩ := c
  refine mem_biUnion.mpr ⟨(i,e ∘ L.get,boardMap e w),mem_product.mpr ⟨a,mem_univ _⟩,?_⟩
  simp only [← List.map_ofFn,List.ofFn_get]
  exact listed A (sumsAt A K s) K L b (sums_move K b s) xs u z

end QIso.Summands

