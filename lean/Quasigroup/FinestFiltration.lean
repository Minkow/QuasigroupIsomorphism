import Quasigroup.FinestDrop

/-! The ascending sequence of vectors killed by every displacement word of a given length. It is defined on the original module, independently of a chosen flag. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
  (H : Subgroup G)
open Separation

def layer (V : Type u) [AddCommGroup V] [DistribMulAction G V] : ℕ → AddSubgroup V
  | 0 => ⊥
  | n+1 => {
      carrier := {x | ∀ g ∈ H, g • x - x ∈ layer V n}
      zero_mem' := fun g _ => by simp
      add_mem' := by
        intro x y hx hy g a
        rw [smul_add,add_sub_add_comm]
        exact add_mem (hx g a) (hy g a)
      neg_mem' := by
        intro x hx g a
        rw [smul_neg,neg_sub_neg,←neg_sub]
        exact neg_mem (hx g a) }

theorem layer_zero : layer H V 0 = ⊥ := rfl

theorem next {x : V} {n : ℕ} : x ∈ layer H V (n+1) ↔
    ∀ g ∈ H, g • x - x ∈ layer H V n := Iff.rfl

theorem rising (V : Type u) [AddCommGroup V] [DistribMulAction G V] :
    Monotone (layer H V) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [layer_zero]; exact bot_le
  | succ n ih => exact fun _ a g h => ih (a g h)

theorem preserves (g : G) (a : g ∈ H) {n : ℕ} {x : V} (m : x ∈ layer H V n) :
    g • x ∈ layer H V n := by
  have u := (rising H V (Nat.le_succ n) m : x ∈ layer H V (n+1)) g a
  simpa using add_mem u m

theorem by_words {n : ℕ} (x : V) :
    x ∈ layer H V n ↔
      ∀ l : List G, (∀ g ∈ l, g ∈ H) → l.length = n → displace l x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [layer_zero,AddSubgroup.mem_bot]
    exact ⟨fun h l _ a => by rw [List.length_eq_zero_iff.mp a,h]; rfl,fun h => h [] (by simp) rfl⟩
  | succ n ih =>
    rw [next]
    constructor
    · rintro h (_|⟨g,l⟩) a b
      · simp at b
      exact (ih _).mp (h g (a g (by simp))) l (fun t m => a t (by simp [m]))
        (Nat.succ.inj b)
    intro h g a
    exact (ih _).mpr fun l t m =>
      h (g::l) (List.forall_mem_cons.mpr ⟨a,t⟩) (by simp [m])

end QIso.Finest

