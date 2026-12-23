import Quasigroup.TrimFactor
import Quasigroup.TrimPrice

/-! A concrete subgroup on the split coordinates. It acts trivially on the complement. The charges include all centers and possible index-two corrections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module Clifford.Embedded
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000

open Cut
variable [Finite K] [Finite X] {N : Type v} [Group N] {f : N →* (X ≃ₗ[K] X)}

theorem split (many : 4 < n) (i : Function.Injective f)
    (all : f.range = ⁅isometries O,isometries O⁆) :
    ∃ S : Section N (elementaryGroup O.s (Fin n)), Function.Injective S.map ∧
      S.domain.index ≤ Nat.card X ^ (3 + finrank K C.W) ∧
      ∀ a : S.domain, embed C (S.map a) = f a := by
  let E := elementaryGroup O.s (Fin n)
  let g := (embed C).comp E.subtype
  have eq : g.range = E.map (embed C) := by rw [MonoidHom.range_comp,range_subtype]
  have le : g.range ≤ f.range := by rw [eq,all]; exact in_derived C many
  obtain ⟨S,j,u,v⟩ := factor (g := g) i ((faithful C).comp E.subtype_injective) le
  rw [eq] at u
  have t : f.range ≤ isometries O := by rw [all]; exact commutator_le_self _
  exact ⟨S,j,u.le.trans (price C _ t (by omega)),v⟩

def pairs (t : ℕ) := 4*((t-3)/8)

theorem shape (t : ℕ) : pairs t ≤ (t-3)/2 ∧ t ≤ 2*pairs t + 10 ∧ 4 ∣ pairs t := by
  unfold pairs
  exact ⟨by omega,by omega,dvd_mul_right _ _⟩

theorem trim (O : Polar.Model K X) (r : 19 ≤ finrank K X)
    (i : Function.Injective f) (all : f.range = ⁅isometries O,isometries O⁆) :
    ∃ (C : Polar.Chart O (pairs (finrank K X)))
      (S : Section N (elementaryGroup O.s (Fin (pairs (finrank K X))))),
      Function.Injective S.map ∧ S.domain.index ≤ Nat.card X ^ 13 ∧
      finrank K C.W ≤ 10 ∧ ∀ a : S.domain, embed C (S.map a) = f a := by
  have h := shape (finrank K X)
  obtain ⟨C,_⟩ := Polar.enough O h.1
  have n : 4 < pairs (finrank K X) := by unfold pairs; omega
  obtain ⟨S,j,u,v⟩ := split C n i all
  have w := C.rank
  have b : finrank K C.W ≤ 10 := by omega
  exact ⟨C,S,j,u.trans (Nat.pow_le_pow_right Nat.card_pos (by omega)),b,v⟩

end QIso.Trim

