import Quasigroup.TerminalScanSplit

/-! Run the coupled recursion using the two actual actions and the explicit order of the final board. The color method is called on generated subgroups of the second factor. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
open Schreier Glue FlagScan
namespace Section
variable (p : Section D π back) (fix : B.Fixed (D ⊓ π.ker)) (O : Deck B.X)
    {S : List G} (gen : groupOf S = ⊤)
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (m : Coupled.Methods G C B.X ℕ)

omit [D.Normal] in
include p gen in
theorem full : groupOf (S.map π) = ⊤ := by
  rw [Sims.project,gen]
  exact Subgroup.map_top_of_surjective _ (fun c => ⟨back c,p.image c⟩)

def data :
    letI := O.dec
    letI := p.left fix
    letI := p.right fix
    Coupled.Data G (G ⧸ D) C B.X := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  exact (p.split fix).data (S.map π) O.entries (p.full gen) O.all

def run := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  exact (p.data fix O gen).run m 1 S B.source B.target member O.entries

def Ready : Prop :=
  letI := p.right fix
  Coupled.Valid m π

def answer (good : p.Ready fix m) : B.Answer := by
  letI := O.dec
  letI := p.left fix
  letI := p.right fix
  let a := p.data fix O gen
  have k := a.correct m O.all good ok 1 S B.source B.target
  refine ⟨(p.run fix O gen m (member := member)).state,fun g => Iff.trans ?_ (k g)⟩
  exact ⟨fun h => ⟨show (1:G)⁻¹*g ∈ groupOf S by rw [gen]; exact Subgroup.mem_top _,h⟩,And.right⟩

end Section

end QIso.TerminalScan

