import Quasigroup.TerminalScanAction

/-! Use the two coordinate actions of the lifted permutation representation. The right factor can be an image subgroup. No group complement is chosen. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
namespace Section
variable (p : Section D π back) (fix : B.Fixed (D ⊓ π.ker))

def left := Board.byLeft (b := B) (p.product fix)
def right := Board.byRight (b := B) (p.product fix)

def split :
    letI := p.left fix
    letI := p.right fix
    Coupled.Action G (G ⧸ D) C B.X := by
  letI := p.left fix
  letI := p.right fix
  refine ⟨QuotientGroup.mk' D,π,?_,?_⟩
  · intro g y
    let ρ := p.product fix
    change MulAction.toPermHom G B.X g y =
      ρ (QuotientGroup.mk g,1) (ρ (1,π g) y)
    rw [←Equiv.Perm.mul_apply,←map_mul]
    have e : ((QuotientGroup.mk g,1) : (G ⧸ D) × C) * (1,π g) = paired π D g := by
      ext <;> simp [paired]
    rw [e]
    exact congrArg (fun w : Equiv.Perm B.X => w y) (p.realizes fix g).symm
  intro f c y
  let ρ := p.product fix
  change ρ (f,1) (ρ (1,c) y) = ρ (1,c) (ρ (f,1) y)
  rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul]
  simp

theorem right_effect (c : C) (y : B.X) :
    letI := p.right fix
    c • y = back c • y := by
  change p.product fix (1,c) y = MulAction.toPermHom G B.X (back c) y
  have k : QuotientGroup.mk' D (back c) = 1 := (QuotientGroup.eq_one_iff _).mpr (p.inside _)
  have e : paired π D (back c) = (1,c) := Prod.ext k (p.image c)
  rw [←e]
  exact congrArg (fun w : Equiv.Perm B.X => w y) (p.realizes fix _)

end Section

end QIso.TerminalScan

