import Quasigroup.FlagShearGrowth
import Quasigroup.FlagShearSeries

/-! Supply subgroup membership via the original coordinates. After the forward steps every element acting trivially on successive quotients fixes the terminal positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}
namespace Filtration
variable (F : Filtration A ρ h) {g f : G}

theorem power_height (h : ℕ) : 8^Nat.clog 2 h ≤ (2*(h+1))^3 := by
  have u : 2^Nat.clog 2 h ≤ 2*(h+1) := by
    cases e : Nat.clog 2 h with
    | zero => simp; omega
    | succ k =>
      have r := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
        (show k < Nat.clog 2 h by omega)
      rw [pow_succ']
      omega
  rw [show 8 = 2^3 by decide,← pow_mul,Nat.mul_comm 3,pow_mul]
  exact Nat.pow_le_pow_left u _

variable [Fintype I]

def check (ρ : G →* Changes A) (g : G) (L : List G) :=
  member A (ρ g) (L.map ρ)

include F in
theorem check_ok (g : G) (L : List G) :
    check ρ g L = true ↔ g ∈ groupOf L := by
  rw [check,member_iff,Sims.project]
  exact ⟨fun ⟨u,m,e⟩ => F.faithful e ▸ m, fun m => ⟨g,m,rfl⟩⟩

variable [Finite G] (sq : Squarefree n) (multiple : ∀ i, (A i).p ∣ n) (b : Board G)

def route : Board.Route b (F.level 1) n (Nat.clog 2 h) :=
  (F.chain sq multiple _ (Nat.le_pow_clog (by decide) _)).start _ F.check_ok b

theorem length_limit (bound : extent n b ≤ 2^d) :
    (F.route sq multiple b).last.degree + 1 ≤ 2^(d*(2*(h+1))^3) := by
  refine (FlagShear.size _ F.check_ok (F.chain sq multiple _ (Nat.le_pow_clog (by decide) _))
    b bound).trans ?_
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d (power_height _))

end Filtration

end QIso.FlagShear

