import Quasigroup.FibreWindowList
import Quasigroup.FibreMeterAll

/-! A Boolean comparison on a complete list is exactly transport of a subset. The reverse direction uses the inverse permutation, so repeated encodings would not lose a color. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Records FibreMeter
variable {X : Type u} [DecidableEq X] (ρ : H →* Perm X) (T : List H)
    (D : List X) (A B : Set X) {r : Rate} {m : ℕ} (C : Colors H r m)

def shade (A : Set X) (x : X) : Bool := decide (x ∈ A)

def compareSets : r.Shot H := by
  letI := MulAction.compHom X ρ
  exact C.ask X T D (shade A) (shade B)

theorem compareSets_ok (all : ∀ x : X, x ∈ D) (len : D.length ≤ m) :
    (reply (compareSets ρ T D A B C).state).Correct (fun g => g ∈ groupOf T ∧ ρ g '' A = B) := by
  letI := MulAction.compHom X ρ
  intro g
  refine Iff.trans ?_ (C.ok X T D (fun _ _ _ _ => all _) len (shade A) (shade B) g)
  apply and_congr_right'
  change ρ g '' A = B ↔ ∀ x ∈ D, shade A x = shade B (ρ g x)
  simp only [shade,decide_eq_decide]
  have iso (x : X) : ρ g x ∈ ρ g '' A ↔ x ∈ A :=
    ⟨fun ⟨_,e,h⟩ => (ρ g).injective h ▸ e,Set.mem_image_of_mem _⟩
  constructor
  · intro h x _
    rw [←h]
    exact (iso x).symm
  intro h
  ext y
  obtain ⟨x,rfl⟩ := (ρ g).surjective y
  rw [iso]
  exact h x (all x)

end QIso.FibreWindow

