import Quasigroup.CarryMatrix

/-! The coordinate homomorphism on the entire product of axes has exactly the same kernel as the auxiliary projection. Count dimensions with multiplicity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
open Entropy.Window
variable (l : List Axis.{u})

def gl : List Axis.{u} → Bundle.{0}
  | [] => ⟨PUnit⟩
  | a::l => ⟨(gl l).T × a.Ringˣ⟩

def encode : (l : List Axis.{u}) → (space l).T →* (gl l).T
  | [] => 1
  | a::l => (encode l).prodMap a.matrix

theorem exact_encoding : Function.Injective (encode l) := by
  induction l with
  | nil =>
    intro x y _
    change PUnit.{u+1} at x y
    exact Subsingleton.elim (α := PUnit.{u+1}) x y
  | cons a l ih =>
    intro x y h
    change (space l).T × AddAut a.V at x y
    change ((encode l) x.1,a.matrix x.2) = ((encode l) y.1,a.matrix y.2) at h
    exact Prod.ext (ih (Prod.mk.inj h).1) (a.faithful (Prod.mk.inj h).2)

def display (D : Cover G (space l).T) := (encode l).comp D.matrices

theorem display_ker (D : Cover G (space l).T) : (display l D).ker = D.matrices.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,display,MonoidHom.comp_apply,
    ← (encode l).map_one,(exact_encoding l).eq_iff]

def dimensions := (l.map Axis.dim).sum

theorem rank_bound : (dimensions l : ℝ) ≤ volume l := by
  induction l with
  | nil => simp [dimensions,volume]
  | cons a l ih =>
    change (↑(a.dim+dimensions l) : ℝ) ≤ logOrder a.V + volume l
    rw [Nat.cast_add]
    exact add_le_add a.dimension ih

theorem weighted : (l.map (fun a => (a.dim:ℝ)*Real.logb 2 a.p)).sum = volume l := by
  simp only [volume,Axis.bits]

end QIso.Carry

