import Supplement.PolarPair.Reach

/-!
# Recovering the linear subgroup

Move each jump to start at 2. Its endpoint is then outside the
support of the torus. Diagonal scaling gives every coefficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 16 ≤ n} {s : ℕ}
open BlockTest
variable {L : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)} {k : Fin n}

theorem propagate (w : Weights (LinearPair.std K room) A (finRotate n) f) (h : A ∈ L)
    (u : Kˣ) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers u) (p : diagonal m room u ∈ L)
    {a : Fin 16} (z : 3 ≤ a.val) (v : a.val ≤ 4) (r : (0 : Fin 16) ≠ a)
    {c : K} (nz : c ≠ 0) (q : move K (apart m r) c ∈ L) :
    ∀ i, Reach L i ((finRotate n^a.val) i) := by
  obtain ⟨e,t⟩ := weight_power w 2
  have y := LinearPair.advance room t (L.pow_mem h 2) (apart m r) q
  let j := (finRotate n^2) (site m a)
  have k : j.val = a.val + 2 := shifted (by change a.val + 2 < n; omega)
  have k₂ : (site m 2).val = 2 := rfl
  have k₃ : (site m 3).val = 3 := rfl
  have d : site m 2 ≠ j := by omega
  have g : j ≠ site m 3 := by omega
  have l : (finRotate n^a.val) (site m 2) = j := by
    apply Fin.ext
    rw [shifted (by omega),k]
    omega
  have b : (finRotate n^2) (site m 0) = site m 2 := position m (by decide)
  simp only [b] at y
  apply every_jump m w h (i := site m 2)
  rw [l]
  intro _
  exact LinearPair.scale room u gen d (diagonal_edge m) g p _
    (div_ne_zero (mul_ne_zero (e (site m 0)).ne_zero nz) (e (site m a)).ne_zero) y

namespace Packet
variable (B : Packet C m)

theorem recover_linear (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (u : Kˣ) (gen : ∀ t : Kˣ, t ∈ Submonoid.powers u)
    (h : linear C A ∈ H) (p : linear C (diagonal m room u) ∈ H) (x : B.joined ∈ H) :
    ContainsLinear C H := by
  let L := H.comap (linear C)
  obtain ⟨a,na,r⟩ := B.jump3 w h x
  obtain ⟨b,nb,s⟩ := B.jump4 w h x na r
  have l := propagate (L := L) (m := m) w h u gen p
    (by decide) (by decide) (by decide : (0 : Fin 16) ≠ 3) na r
  have q := propagate (L := L) (m := m) w h u gen p
    (by decide) (by decide) (by decide : (0 : Fin 16) ≠ 4) nb s
  have t := all_from_jumps m l q
  intro g
  exact show g ∈ L from t.symm ▸ Subgroup.mem_top g

end Packet

end QIso.Supplement.PolarPair
