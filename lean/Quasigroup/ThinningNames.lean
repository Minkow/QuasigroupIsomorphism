import Quasigroup.ThinningFinish

/-! Replay the source path by its ordered target values. No target shift-selection test enters this argument. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}
variable {J : Type w} (H : Finset J) (D : J → Finset Y)

def names (Y : Type v) [Fintype Y] (k : ℕ) :=
  H ×ˢ (univ : Finset (Fin k → Y))

def next {k : ℕ} (z : J × (Fin k → Y)) :=
  follow (D z.1) (List.ofFn z.2)

omit [AddCommGroup Y] [DecidableEq Y] in
theorem names_cost (k : ℕ) (old : H.card ≤ 2^(d*l)) (small : Fintype.card Y ≤ 2^d) :
    (names H Y k).card ≤ 2^(d*(l+k)) := by
  rw [names,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
    Nat.mul_add,pow_add,pow_mul 2 d k]
  exact Nat.mul_le_mul old (Nat.pow_le_pow_left small _)

omit [Fintype X] in
theorem related_path (path : List X) (e : X ≃+ Y) (v : Related H A D e) :
    Related (names H Y path.length) (follow A path) (next D) e := by
  obtain ⟨j,u,c⟩ := v
  refine ⟨(j,e ∘ path.get),mem_product.mpr ⟨u,mem_univ _⟩,?_⟩
  simp only [next,← List.map_ofFn,List.ofFn_get]
  exact follow_change _ e c path

end QIso.Thinning

