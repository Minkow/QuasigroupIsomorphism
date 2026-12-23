import Supplement.AllOrders.Direct
import Quasigroup.CacheExpense

/-!
# Charging the direct branch

We count one predicate test and two arrays of positions per candidate,
and the actual packed sifts. The same finite allowance also bounds the
length of the rejection record. The input predicates are not bit-priced.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders.Direct
open Equiv Short Schreier Glue Sims.Cache
variable {A : Type} [Fintype A] {N l : ℕ} (F : Goal (Perm A)) (e : A ≃ Fin N)
  (x : ℕ) (small : Nat.card F.source ≤ 2^l)

def sifts :=
  match raw F with
  | none => 0
  | some (_,L) => tests (List.finRange N) N (encode e).toMonoidHom L

def output : Output A :=
  ⟨answer F e,(1+2*x)*(choices A).length + sifts F e,data F,read F⟩

def budget (N l x : ℕ) :=
  2*N.factorial + ((1+2*x)*N.factorial + (N.factorial+(N*N+l)*width (N*N) l))

include small

theorem short {a : Perm A} {L : List (Perm A)} (t : answer F e = some (a,L)) :
    L.length ≤ l := by
  have p := exact_answer F e
  rw [t] at p
  have s := Colors.compression_size e t
  rw [p.2] at s
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (s.trans small)

theorem sift_bound :
    sifts F e ≤ N.factorial+(N*N+l)*width (N*N) l := by
  rw [sifts]
  cases i : raw F with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨a,L⟩ := y
    let B := build (List.finRange N) N (encode e).toMonoidHom L
    have o : answer F e = some (a,B.1) := by rw [answer,i]; rfl
    have b := Sims.Cache.bound (Nat.card_fin _).le Sims.Packed.base L (short F e small o)
    rw [List.length_finRange] at b
    exact b.trans (Nat.add_le_add_right ((Nat.le_succ _).trans (input_size F e i)) _)

theorem correct : Correct (output F e x) F l (budget N l x : ℝ) := by
  refine ⟨exact_answer F e,fun _ _ => short F e small,⟨rejection F e,?_⟩,?_⟩
  · apply Nat.cast_le.mpr
    change (data F).length ≤ budget N l x
    rw [data_length F e]
    exact Nat.le_add_right _ _
  apply Nat.cast_le.mpr
  change (1+2*x)*(choices A).length + sifts F e ≤ budget N l x
  rw [choice_count e]
  exact (Nat.add_le_add_left (sift_bound F e small) _).trans (Nat.le_add_left _ _)

end QIso.Supplement.AllOrders.Direct
