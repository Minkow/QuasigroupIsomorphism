import Quasigroup.WindowRunInput

/-! The outcome uses only the finite codes returned by the program. Restore their short words under the original observation map, with the same group law. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}
variable [Fintype Ω] [NeZero p] {X : Ω → G}
variable [Nonempty Ω] [DecidableEq G] [Fintype G] {D : Data Ω G p r}
namespace Data.Sound
variable (d : Sound D W X) (Q : W.Selection X r) (hP : ∀ x : G, p • x = 0)
  (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32)

def table : Coding (d.normalized Q.room) r D.input.finish :=
  (d.represents Q.room hP).output ((d.local_view Q.room).agrees.selection Q) L hL small

def space : letI := (d.table Q hP L hL small).group; W.Space ↥D.input.finish r :=
  let c := d.table Q hP L hL small
  letI := c.group
  (d.local_view Q.room).agrees.symm.transfer c.space

theorem canonical :
    letI := (d.table Q hP L hL small).group
    W.Canonical X r (d.space Q hP L hL small).code := by
  let c := d.table Q hP L hL small
  letI := c.group
  have e := (d.local_view Q.room).agrees
  have opt : (d.normalized Q.room).Canonical X r c.space.code := by
    rw [c.code]
    exact (d.represents Q.room hP).finish (e.selection Q) L hL small
  exact e.symm.canonical c.space (by have := Q.large; omega) (e.fits Q.letters.short) opt

end Data.Sound

end QIso.WindowRun

