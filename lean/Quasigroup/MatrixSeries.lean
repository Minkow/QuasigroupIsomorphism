import Quasigroup.MatrixLayer

/-! A filtration of the original module suffices. Quotienting by the
kernel translations precedes the entire walk, so the kernel is paid only once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

structure Series (C : Type w) [Group C] (M : Type v) [AddCommGroup M]
    [DistribMulAction C M] (n : ℕ) where
  F : ℕ → AddSubgroup M
  stable : ∀ j, InvariantUnder C (F j)
  down : ∀ j, F (j+1) ≤ F j
  top : F 0 = ⊤
  bot : F n = ⊥
  solve : ∀ j, j < n → Piece (stable (j+1)) (stable j)

namespace Series
variable (L : Series C M n)

def run [Finite J] [Finite Y] (x : Input J) (inj : Function.Injective π) (R : Within π M Y)
    (P : Patch J Y) (w : Y) : Result (fun g => P.error g = w) n := by
  letI := DistribMulAction.compHom M π
  let G := fun j => R.image (L.F j)
  let a := fun j => R.image_stable (embeddingStable π (L.stable j))
  have e := full_image R L.F L.top L.bot
  let y := series G a (fun j => R.image_mono (L.down j)) e.1 (e := n)
    (fun j m => factorSolver R _ _ (L.down j) x inj (L.solve j m)) P w
    (initial x.test _ x.all) e.2
  exact (y.recount (Nat.zero_add _)).change (fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩)

def embedded : Embedded C M :=
  fun _ _ _ x _ inj _ _ _ _ R P w => ⟨reply (L.run x inj R P w).state,(L.run x inj R P w).correct⟩

theorem generators [Finite J] [Finite Y] (x : Input J) (inj : Function.Injective π)
    (R : Within π M Y) (P : Patch J Y) (w : Y) :
    (L.embedded J x π inj Y R P w).val.number ≤ Nat.log2 (Nat.card J) :=
  Patch.size_compressed (L.run x inj R P w).small

def matrix {p : ℕ} [Fact p.Prime] (k : ∀ x : M, p • x = 0) (tables : Tables.{u,w} C) :
    MatrixSolver.{u,v,w} C M := byImage k tables L.embedded.image

end Series

end QIso.Mixed
