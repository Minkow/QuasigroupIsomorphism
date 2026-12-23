import Quasigroup.CrossDescent

/-! Replace a distinct letter by a commutator. Only the
conjugating letter has to pass through the already changed prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {I : Type w} {s : I → G} {ρ : Rep G M} {n : ℕ}

theorem replace_one (A B : End M) (a : Commute (act ρ y) A)
    (b : Commute (act ρ y) B) (c : Commute (act ρ x) B)
    (h : A*(act ρ x-1)*B = 0) : A*(act ρ ⁅x,y⁆-1)*B = 0 := by
  have q : A*act ρ x*B = A*B := by rwa [mul_sub,mul_one,sub_mul,sub_eq_zero] at h
  have d : A*act ρ ⁅x,y⁆*B*act ρ (y*x) = A*B*act ρ (y*x) := by
    have z : ⁅x,y⁆*(y*x) = x*y := by
      rw [commutatorElement_def,←mul_assoc,inv_mul_cancel_right,inv_mul_cancel_right]
    have e := (b.mul_left c).eq
    rw [map_mul, mul_assoc _ B,←e,←mul_assoc, mul_assoc A,←map_mul,←map_mul,z,
      map_mul,←mul_assoc, mul_assoc _ (act ρ y),b.eq,←mul_assoc,q,
      map_mul,←mul_assoc,←(a.mul_right b).eq,mul_assoc (act ρ y),mul_assoc A B,
      ←c.eq,←mul_assoc A,q]
  have e := congrArg (fun T => T*act ρ (y*x)⁻¹) d
  dsimp only at e
  rw [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one,
    mul_assoc (A*B),←map_mul,mul_inv_cancel,map_one,mul_one] at e
  rw [mul_sub,mul_one,sub_mul,e,sub_self]

structure Apart (s g : I → G) : Prop where
  self : ∀ i j, i ≠ j → Commute (s i) (s j)
  tail : ∀ i j, i ≠ j → Commute (g i) (s j)
  front : ∀ i j, i ≠ j → Commute (g i) ⁅s j,g j⁆

variable {g : I → G}

theorem Apart.change (p : Apart s g) (L : List I) (d : L.Nodup)
    (A : End M) (f : ∀ i ∈ L, Commute (act ρ (g i)) A)
    (h : A * word ρ s L = 0) : A * word ρ (fun i => ⁅s i,g i⁆) L = 0 := by
  induction L generalizing A with
  | nil => exact h
  | cons i L ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp d
    have e (j) (u : j ∈ L) : i ≠ j := fun t => m (t.symm ▸ u)
    rw [word_cons,←mul_assoc] at h ⊢
    apply ih n
    · intro j t
      exact (f _ (List.mem_cons_of_mem _ t)).mul_right
        (((p.front j i (e j t).symm).map _).sub_right (Commute.one_right _))
    exact replace_one _ _ (f i (List.mem_cons_self ..))
      (word_comm _ (fun j t => p.tail i j (e j t)))
      (word_comm _ (fun j t => p.self i j (e j t))) h

theorem Apart.replace (p : Apart s g) {L : List I} (d : L.Nodup)
    (h : word ρ s L = 0) : word ρ (fun i => ⁅s i,g i⁆) L = 0 := by
  simpa only [one_mul] using p.change L d (1 : End M) (fun _ _ => Commute.one_right _)
    (by rw [h,mul_zero])

end QIso.Cross
