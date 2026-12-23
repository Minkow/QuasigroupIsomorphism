import Quasigroup.FlagShearModuli

/-! A normal series for the entire shear kernel. Every step carries a compressed generating list and uses one cyclic component per prime, including unused primes of the common modulus. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
namespace Filtration
variable (F : Filtration A ρ h) {g f : G}
variable [Finite G] (sq : Squarefree n) (multiple : ∀ i, (A i).p ∣ n)

def generators (s : ℕ) := Short.subset (Set.univ : Set (F.level s)) |>.choose

theorem generated (s : ℕ) : groupOf (F.generators s) = ⊤ := by
  have y := (Short.subset (Set.univ : Set (F.level s))).choose_spec.2.1
  exact y.trans Subgroup.closure_univ

theorem gen_bits (s : ℕ) : 2^(F.generators s).length ≤ Nat.card G := by
  have y := (Short.subset (Set.univ : Set (F.level s))).choose_spec.2.2
  exact y.trans (Nat.card_le_card_of_injective (fun g => g.val.val)
    (fun _ _ e => Subtype.ext (Subtype.ext e)))

def layer (s : ℕ) : Board.LayerData (F.level (2*s)) (F.level s) n where
  den := F.normal _
  num := F.normal _
  K := Primes n
  indexing := inferInstance
  m := fun j => j.val
  positive j := (prime j).pos
  coprime := FlagShear.coprime
  abelian := by
    rw [FlagShear.product sq]
    exact F.section_ok multiple _
  size := sum_limit sq
  elements := F.generators s
  gen := F.generated _

def down : ∀ k : ℕ, Board.Series n (F.level (2^k)) (F.level 1) k
  | 0 => .stop
  | k+1 => by
    rw [pow_succ']
    exact .step (F.layer sq multiple (2^k)) (down k)

def chain (k : ℕ) (enough : h ≤ 2^k) : Board.Series n ⊥ (F.level 1) k :=
  F.vanishes enough ▸ F.down sq multiple k

end Filtration

end QIso.FlagShear

