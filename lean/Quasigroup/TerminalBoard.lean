import Quasigroup.TerminalAction
import Quasigroup.CoupledDirect

/-! On the terminal board the coupled recursion needs a lifter
and color transport for subgroups of the second factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

variable {F C : Type u} [Group F] [Group C] (π : G →* F × C)
    (onto : Function.Surjective π) (kernel : π.ker ≤ N) (fix : b.Fixed N)

def Ready (m : Coupled.Methods G C b.X ℕ) : Prop :=
  letI := byRight (b := b) (descends π onto kernel fix).choose
  Coupled.Valid m ((MonoidHom.snd F C).comp π)

variable (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (T : List G) (gen : groupOf T = ⊤)

def terminal (m : Coupled.Methods G C b.X ℕ)
    (valid : Ready π onto kernel fix m) : b.Answer := by
  let ρ := (descends π onto kernel fix).choose
  letI := byLeft (b := b) ρ
  letI := byRight (b := b) ρ
  let f := (MonoidHom.snd F C).comp π
  have full : groupOf (T.map f) = ⊤ := by
    rw [Sims.project,gen]
    apply Subgroup.map_top_of_surjective
    intro c
    obtain ⟨g,e⟩ := onto (1,c)
    exact ⟨g,congrArg Prod.snd e⟩
  let U : List b.X := Finset.univ.toList
  have all (y : b.X) : y ∈ U := by simp [U]
  let d := (splitAction π onto kernel fix).data (T.map f) U full all
  have t := d.correct m all valid ok 1 T b.source b.target
  refine ⟨_,fun g => Iff.trans ?_ (t g)⟩
  exact ⟨fun h => ⟨show (1:G)⁻¹*g ∈ groupOf T by rw [gen]; exact Subgroup.mem_top _,h⟩,And.right⟩

namespace Route
variable {t : ℕ} (r : Route b N e t)

def finish (m : Coupled.Methods G C r.last.X ℕ)
    (valid : Ready π onto kernel r.fixed m) (a : r.need) : b.Answer :=
  r.restore a (terminal π onto kernel r.fixed member ok T gen m valid)

end Route

end Board
end QIso.Shifts
