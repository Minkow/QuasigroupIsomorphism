import Quasigroup.AxisPlaceSingle

/-! On three commuting axes a product of three conjugators has the same effect on each letter as its own factor. The ambient rows may coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisPlace
open Matrix AxisFrame AxisHold AxisScreen Cross
universe u v w
variable {G W : Type u} [Group G] [Group W] {l q p d a r b : ℕ}
    [Fact l.Prime] {t : Fin 3 → W}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 200000

open Function
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

variable (D : Fin 3 → Lane N I W l q)

def Apart := ∀ i j, i ≠ j → ∀ a ∈ (D i).F.range, ∀ c ∈ (D j).F.range, Commute a c

def join (g : Fin 3 → W) := g 0 * g 1 * g 2

theorem join_act (g : Fin 3 → W) (i : Fin 3) (x : W)
    (other : ∀ j, j ≠ i → Commute (g j) x)
    (post : ∀ j, j ≠ i → Commute (g j) (g i*x*(g i)⁻¹)) :
    join g * x * (join g)⁻¹ = g i * x * (g i)⁻¹ := by
  have seq (u v y : W) : u*v*y*(u*v)⁻¹ = u*(v*y*v⁻¹)*u⁻¹ := by
    simp only [_root_.mul_inv_rev,mul_assoc]
  have quiet {a y : W} (z : Commute a y) : a*y*a⁻¹ = y := mul_inv_eq_iff_eq_mul.mpr z.eq
  unfold join
  rw [seq,seq]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [quiet (other 2 (by decide)),quiet (other 1 (by decide))]
  · rw [quiet (other 2 (by decide)),quiet (post 0 (by decide))]
  rw [quiet (post 1 (by decide)),quiet (post 0 (by decide))]

theorem conjugate (sep : Apart D) (g : Fin 3 → W) (pos : ∀ i, g i ∈ (D i).F.range) :
    turn (fun i => (D i).letter) (join g) = fun i => g i * (D i).letter * (g i)⁻¹ := by
  funext i
  apply join_act
  · exact fun j e => sep _ _ e _ (pos j) _ (D i).on_axis
  intro j e
  exact sep _ _ e _ (pos j) _ ((D i).F.range.mul_mem
    ((D i).F.range.mul_mem (pos i) (D i).on_axis) ((D i).F.range.inv_mem (pos i)))

end QIso.AxisPlace

