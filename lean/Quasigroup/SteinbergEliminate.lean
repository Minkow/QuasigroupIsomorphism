import Quasigroup.SteinbergSwitch
import Quasigroup.SteinbergStabilizer

/-! Return to the initial pivot is forced by the projected vector. The coefficient test then removes the column in the cover, leaving the base for induction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover
variable {e : N} {de : d ≠ e}

theorem find_chart [Finite K] (hd : d ∈ S) (he : e ∈ S) (de : d ≠ e)
    (hx : x ∈ E.block S) : ∃ i ∈ S, E.chart S de i x := by
  refine E.grid_induction (p := fun g => ∃ i ∈ S, E.chart S de i g)
    ⟨d,hd,1,one_mem _,1,.inl ⟨rfl,E.ground S de⟩,(one_mul _).symm⟩ ?_ hx
  rintro k l hk hl kl a g _ ⟨i,hi,h⟩
  exact E.next_chart hd he hi hk hl kl a h

theorem return_pivot (hx : E.chart S de i x) (q : E.π x • Special.axis K d = Special.axis K d) :
    i = d ∧ x ∈ E.base S d := by
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  obtain ⟨t,ht⟩ := E.transit_entry hz
  rw [map_mul,MulAction.mul_smul] at q
  have a := congrFun q i
  rw [E.pivot_fixed hy,ht,Pi.single_eq_same,Special.axis] at a
  have b : i = d := by
    by_contra h
    rw [Pi.single_eq_of_ne h] at a
    exact t.ne_zero a
  subst i
  rw [Pi.single_eq_same] at a
  have u : E.π z • Special.axis K d = Special.axis K d := by
    rw [ht,a,Special.axis]
  rw [u] at q
  rw [E.col_detect hy q,one_mul]
  exact ⟨rfl,E.platform_detect (E.transit_same hz) u⟩

theorem block_faithful [Finite K] (S : Finset N) : E.faithful S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro x hx q
    by_cases p : ∃ d ∈ S, ∃ e ∈ S, d ≠ e
    · obtain ⟨d,hd,e,he,de⟩ := p
      obtain ⟨i,_,c⟩ := E.find_chart hd he de hx
      have eq : E.π x • Special.axis K d = Special.axis K d := by rw [q,one_smul]
      exact E.base_detect (ih _ (Finset.erase_ssubset hd)) (E.return_pivot c eq).2 q
    · exact E.grid_induction (p := fun g => g = 1) rfl
        (fun {k l} hk hl kl => (p ⟨k,hk,l,hl,kl⟩).elim) hx

end Cover

end QIso.Steinberg

