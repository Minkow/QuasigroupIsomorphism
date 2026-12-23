import Quasigroup.FlagShearPull
import Quasigroup.FlagShearRoute
import Quasigroup.DiagonalActionComplete

/-! Package the genuine last position action, a proof of forward necessity, the recovery procedure and short generators of the invisible kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
variable {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B} {b : Board G}
  {T W a : ℕ} {η ζ ξ : ℝ}

structure EndStage (b : Board G) (π : G →* Changes B) (n t : ℕ) where
  onto : Function.Surjective π
  route : Board.Route b π.ker n t
  forward : ∀ g, b.Match g → route.last.Match g
  K : List G
  exact : groupOf K = π.ker
  short : 2^K.length ≤ Nat.card G

namespace Filtration
variable (F : Filtration A ρ h) [Fintype I] [Finite G]
    (sq : Squarefree n) (multiple : ∀ i, (A i).p ∣ n) (b : Board G)

theorem necessary {g : G} (m : b.Match g) : (F.route sq multiple b).last.Match g :=
  FlagShear.forward _ F.check_ok (F.chain sq multiple _ (Nat.le_pow_clog (by decide) _))
    b b.first m

def kernel := (F.generators 1).map (F.level 1).subtype

omit [Fintype I] in
theorem kernel_gen : groupOf F.kernel = F.level 1 := by
  rw [kernel,Sims.project,F.generated]
  apply le_antisymm (Subgroup.map_subtype_le _)
  exact fun g m => ⟨⟨g,m⟩,Subgroup.mem_top _,rfl⟩

include sq multiple in
theorem finish (onto : Function.Surjective π) (eq : π.ker = F.level 1) (bound : extent n b ≤ 2^d) :
    ∃ j : EndStage b π n (Nat.clog 2 h),
      j.route.last.degree+1 ≤ 2^(d*(2*(h+1))^3) := by
  have k : ∃ r : Board.Route b π.ker n (Nat.clog 2 h),
      (∀ g, b.Match g → r.last.Match g) ∧ r.last.degree+1 ≤ 2^(d*(2*(h+1))^3) := by
    rw [eq]
    exact ⟨F.route sq multiple b,fun _ => F.necessary sq multiple b,F.length_limit sq multiple b bound⟩
  obtain ⟨r,g,c⟩ := k
  exact ⟨⟨onto,r,g,F.kernel,F.kernel_gen.trans eq.symm,by
    rw [kernel,List.length_map]; exact F.gen_bits _⟩,c⟩

end Filtration

end QIso.FlagShear

