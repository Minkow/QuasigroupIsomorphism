import Quasigroup.QuadKernel

/-! The bounded check is exact. Each encoded word lifts to the generated group even when coefficients are taken modulo a composite integer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {Γ : Set (Pair n G)} {k : ℕ}
variable {M : AddSubgroup (Form G)}

def build (v : Option (Γ × ZMod n)) : AddSubgroup.closure Γ :=
  match v with
  | none => 0
  | some (a,c) => c.val • (⟨a.val,AddSubgroup.subset_closure a.property⟩ : AddSubgroup.closure Γ)

omit [Fintype G] in
theorem build_val (v : Option (Γ × ZMod n)) (x : G) :
    (build v).val.1 x = letter v x := by
  rcases v with _|⟨a,c⟩
  · rfl
  change c.val • a.val.1 x = c * a.val.1 x
  rw [nsmul_eq_mul,ZMod.natCast_zmod_val]

def evaluateAt (x : G) : AddSubgroup.closure Γ →+ ZMod n :=
  AddMonoidHom.mk' (fun v => v.val.1 x) fun _ _ => rfl

omit [Fintype G] in
theorem realize (u : Fin k → Option (Γ × ZMod n)) :
    (∑ i, build (u i)).val.1 = word u := by
  funext x
  change evaluateAt x (∑ i, build (u i)) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => build_val _ _

omit [Fintype G] in
theorem clean (m : Γ ⊆ valid n M)
    (f : Function.Injective (fun v : AddSubgroup.closure Γ => v.val.2)) :
    Clean Γ k := by
  intro u e
  let w := ∑ i, build (u i)
  have r : w.val.1 = word u := realize u
  have v : w.val ∈ valid n M := (AddSubgroup.closure_le _).mpr m w.property
  have z : w = 0 := by
    apply f
    change w.val.2 = 0
    ext y x
    rw [← v.2 x y,defect,r,e]
    simp
  exact r.symm.trans (by rw [z]; rfl)

theorem criterion (m : Γ ⊆ valid n M) :
    Clean Γ (slots M) ↔ Function.Injective (fun v : AddSubgroup.closure Γ => v.val.2) :=
  ⟨faithful m,clean m⟩

end Predictor

end QIso.Fourier

