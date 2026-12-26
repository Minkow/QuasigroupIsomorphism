import Supplement.Alternating.Pairs
import Supplement.Alternating.Extension

/-!
# Disjoint conjugates have zero mixed displacement

Any exception would give an exception on every ordered pair in a
disjoint family. The resulting joint weights cannot fit in the module.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Module
universe v
variable {G I D : Type v} [Group G] [Fintype I] [Field D]
  {σ : G →* Perm I} {V : Type v} [AddCommGroup V] {ρ : G →* AddAut V}

theorem Separate.conjugate {x y : G} (s : Separate ρ x y) (t : G) :
    Separate ρ (MulAut.conj t x) (MulAut.conj t y) := by
  have eval (g : G) (v : V) : ρ (MulAut.conj t g) (ρ t v) = ρ t (ρ g v) := by
    change (ρ (MulAut.conj t g) * ρ t) v = (ρ t * ρ g) v
    rw [←map_mul,←map_mul,MulAut.conj_apply,inv_mul_cancel_right]
  intro v
  obtain ⟨w,rfl⟩ := (ρ t).surjective v
  rw [eval,←map_sub,eval,s]

namespace Block
variable (B : Block σ D)

theorem no_pair [Module D V] [Finite V] (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    {r : ℕ} (room : 7*r+2 ≤ Fintype.card I) (low : finrank D V < r.choose 2)
    {a b : G} (s : Disjoint (B.letters a) (B.letters b)) : Separate ρ (B.elt a) (B.elt b) := by
  by_contra bad
  obtain ⟨g,t⟩ := B.many h large room
  let X (i : Fin r) := B.elt (g i)
  let Y (i : Fin r) := B.flip (g i)
  have p (i : Fin r) : X i ^ B.k = 1 := by
    unfold X elt
    rw [←map_pow,B.per,map_one]
  have inv (i : Fin r) : X i * Y i = Y i * (X i)⁻¹ := by
    unfold X Y elt flip
    rw [←map_mul,B.invert,map_mul,map_inv]
  have c (i j : Fin r) : X i * X j = X j * X i := by
    by_cases e : i = j
    · rw [e]
    exact B.commute ((t i j e).mono_right (B.supported B.small (g j)))
  have d (i j : Fin r) (ne : i ≠ j) : X i * Y j = Y j * X i :=
    B.commute ((t i j ne).mono_right (B.supported B.inverter (g j)))
  have m (i j : Fin r) (ne : i ≠ j) : ¬ Separate ρ (X i) (X j) := by
    obtain ⟨u,f,e⟩ := B.transport h large (t i j ne) s
    intro k
    apply bad
    rw [←f,←e]
    exact k.conjugate u
  apply low.not_ge
  simpa only [Fintype.card_fin] using bound lin X Y p B.odd B.good c inv d m

end Block
end QIso.Supplement.Alternating
