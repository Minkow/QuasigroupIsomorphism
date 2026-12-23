import Quasigroup.CarryIntermediate
import Quasigroup.SweepBilling

/-! A comparison input embeds into the previous point group whenever that group is present. If the old record is empty the same reasoning with the trivial group still pays for the recorded inputs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
open Sweep Short Schreier
variable {o : Sheet H K} {l : List Axis.{u}} {d : ℝ} {x y : α}

omit [Fintype α] in
theorem Budget.minimal {s : State (Perm α)} (b : ℝ) (room : volume l ≤ 2*d)
    (u : Based PUnit.{u+1} s) : Budget l b d s := by
  intro r L h
  obtain ⟨π,i⟩ := u r L h
  haveI : Subsingleton (groupOf L) := ⟨fun x y => i (Subsingleton.elim _ _)⟩
  let D : Cover (groupOf L) (space l).T := ⟨⊥,fun x => ⟨1,by
    simpa only [Subsingleton.elim x 1] using
      (Subgroup.one_mem (⊥ : Subgroup (groupOf L × (space l).T)))⟩⟩
  haveI : Subsingleton D.joint := by
    change Subsingleton ↥(⊥ : Subgroup (groupOf L × (space l).T))
    infer_instance
  have z : 0 ≤ d := by linarith [volume_nonneg l]
  refine ⟨D,?_,Cap.soluble⟩
  simp only [bits,Nat.card_unique,Nat.cast_one,Real.logb_one]
  positivity

variable (c : Certified o l b) (room : volume l ≤ 2*d) (visible : H.level ≤ d)
include c room visible

theorem dispatch {s : State (Perm α)}
    (pay : ∀ (J : Type u) [Group J], (Run.fromSheet o).Good J → Based J s) :
    Budget l b d s := by
  cases e : o.data.out with
  | none =>
    apply Budget.minimal b room
    apply pay
    apply Run.Good.load_of
    · rw [e]
      exact Based.empty _
    intro f g z
    rw [e] at z
    exact z.elim
  | some v =>
    obtain ⟨f,L⟩ := v
    exact transfer c ⟨f,L,e⟩ room visible (pay _ (Run.Good.original e))

theorem inspect (K' : Stage Q) (a : Ink α) : ∀ z ∈ (Problem.inspect o K' a).log,
    Budget l b d z.input :=
  fun z e => dispatch c room visible (fun _ _ u => Problem.inspect_groups o K' a u z e)

theorem billed (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
    (K' : Stage Q) (a : Ink α) :
    ∀ z ∈ (Problem.bill o x u K' a).log, Budget l b d z.input :=
  fun z e => dispatch c room visible (fun _ _ t => Problem.bill_groups o x u K' a t z e)

end QIso.Carry

