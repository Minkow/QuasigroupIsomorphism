import Quasigroup.PlaneThreshold
import Quasigroup.PlaneLaws

/-! Conjugation on the whole segment is the direct product of the
quotient actions. Smallness is needed separately in each slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {p r : ℕ}

open Corners
variable {I : Type w} [Fintype I] {g : I → G}

local notation "End" => AddMonoid.End
variable {t : Index s n}

def windowAction (H : Subgroup G) [H.Normal] (s n : ℕ) : G ⧸ H →* End (SumSpace H s n) where
  toFun a := AddMonoidHom.mk' (fun x t => quotientAction H t a (x t))
    (fun x y => by funext t; exact map_add (quotientAction H t a) (x t) (y t))
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change quotientAction H t 1 (x t) = x t
    rw [map_one,AddMonoid.End.one_apply]
  map_mul' a b := by
    apply AddMonoidHom.ext
    intro x
    funext t
    change quotientAction H t (a*b) (x t) =
      quotientAction H t a (quotientAction H t b (x t))
    rw [map_mul]; rfl

theorem window_lift (H : Subgroup G) [H.Normal] (s n : ℕ) (g : G) :
    windowAction H s n (QuotientGroup.mk' H g) = (concrete H s n).rho g := by
  apply (concrete H s n).ext
  intro j h x a
  change _ = (concrete H s n).act g _
  rw [Segment.action _ _ a]
  change windowAction H s n (QuotientGroup.mk' H g) (inject H s n j x) = inject H s n j (byElt g x)
  rw [placed h a,placed h (Segment.stable g a)]
  funext t
  change onSlot H t g _ = _
  by_cases e : t = index h
  · subst t
    rw [Pi.single_eq_same,Pi.single_eq_same,put_conj]
    rfl
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero]

theorem window_power [Finite G] (prime : p.Prime) (pg : IsPGroup p H) (s n : ℕ) :
    ∃ d, Nat.card (SumSpace H s n) = p^d := by
  choose a e using fun t : Index s n => slot_power prime pg t
  exact ⟨∑ t, a t,by rw [SumSpace,Nat.card_pi,←Finset.prod_pow_eq_pow_sum]; simp only [e]⟩

variable [Finite G] {d : I → G ⧸ H} (prime : p.Prime) (pg : IsPGroup p H)
    (b : Planes.System d p) (small : ∀ j, Within s n j → Thin H p (Fintype.card I) j)
include prime pg b small

theorem window_mixed {i j : I} (ne : i ≠ j) :
    MixedZero (windowAction H s n) (d i) (d j) := by
  apply b.mixed
  intro x
  have at_slot (t : Index s n) :
      ∃ y z, quotientAction H t (d i) y = y ∧ quotientAction H t (d j) z = z ∧ y+z = x t := by
    obtain ⟨n,e⟩ := slot_power prime pg t
    refine b.decompose (quotientAction H t) prime e ?_ ne (x t)
    rw [slot_order]
    exact (Nat.pow_le_pow_right Nat.card_pos (show 2 ≤ 10 by decide)).trans_lt
      (small _ (valid t))
  choose y z u v w using at_slot
  exact ⟨y,z,funext u,funext v,funext w⟩

theorem window_tests : ∃ z, Tests (windowAction H s n) d z := by
  obtain ⟨k,e⟩ := window_power prime pg s n
  exact b.choose_scalar _ prime e (fun _ _ v => window_mixed prime pg b small v)

end QIso.Weighted
