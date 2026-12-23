import Quasigroup.PlaneSplit

/-! One family of relations in a group gives the two-coordinate
splitting on every suitable abelian section. None of its lifts need commute. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

variable {C : Type w} [Group C] {p d : ℕ} {t : I → C}

structure System (t : I → C) (p : ℕ) where
  half : PairIndex I → C
  axes : ∀ i j, Commute (half i) (half j)
  swaps : ∀ σ : Equiv.Perm (PairIndex I), ∃ s : C, ∀ i, half i*s = s*half (σ i)
  law : (2 ≠ p ∧ ∀ i, half i*half i = 1) ∨ (3 ≠ p ∧ ∀ i, half i*half i*half i = 1)
  whole : ∀ i, half (true,i)*t i = half (false,i)

namespace System
variable (b : System t p)

def map {B : Type*} [Group B] (π : C →* B) : System (fun i => π (t i)) p where
  half i := π (b.half i)
  axes i j := (b.axes i j).map π
  swaps σ := by
    obtain ⟨s,h⟩ := b.swaps σ
    exact ⟨π s,fun i => by rw [←map_mul,h,map_mul]⟩
  law := b.law.imp
    (fun h => ⟨h.1,fun i => by rw [←map_mul,h.2,map_one]⟩)
    (fun h => ⟨h.1,fun i => by rw [←map_mul,←map_mul,h.2,map_one]⟩)
  whole i := by rw [←map_mul,b.whole]

theorem acts_injectively (ρ : C →* End M) (g : C) : Function.Injective ⇑(ρ g) := by
  intro x y e
  have eq : ρ g⁻¹*ρ g = 1 := by rw [←map_mul,inv_mul_cancel,map_one]
  change (1 : End M) x = (1 : End M) y
  rw [←eq]
  exact congrArg (ρ g⁻¹) e

theorem representation (ρ : C →* End M) : Pairs (fun i => ρ (b.half i)) p where
  axes i j := (b.axes i j).map ρ
  perm σ := by
    obtain ⟨s,h⟩ := b.swaps σ
    exact ⟨ρ s,acts_injectively ρ s,fun i => by rw [←map_mul,h,map_mul]⟩
  law := b.law.imp
    (fun h => ⟨h.1,fun i => by rw [←map_mul,h.2,map_one]⟩)
    (fun h => ⟨h.1,fun i => by rw [←map_mul,←map_mul,h.2,map_one]⟩)

theorem fixes (ρ : C →* End M) (i : I)
    (e : ρ (b.half (false,i)) v = ρ (b.half (true,i)) v) : ρ (t i) v = v := by
  apply acts_injectively ρ (b.half (true,i))
  change (ρ _ * ρ (t i)) v = _
  rw [←map_mul,b.whole]
  exact e

include b in
theorem decompose [Fintype I] [Finite M] (ρ : C →* End M) (prime : p.Prime)
    (order : Nat.card M = p^d) (small : Nat.card M^2 < p^(Fintype.card I ^ 2))
    {i j : I} (ne : i ≠ j) (x : M) :
    ∃ y z : M, ρ (t i) y = y ∧ ρ (t j) z = z ∧ y+z = x := by
  obtain ⟨y,z,p,q,e⟩ := (b.representation ρ).split prime order small ne x
  exact ⟨y,z,b.fixes ρ _ p,b.fixes ρ _ q,e⟩

end System

end QIso.Planes
