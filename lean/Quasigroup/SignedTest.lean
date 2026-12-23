import Quasigroup.SignedReadings

/-! All ten slide identities for actual signed root matrices. The
auxiliary motions are independent of both parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable (P : Fin 6 ↪ I) {L N : Set (Side × I)}

omit [Fintype I] in
theorem unit_apply (d : Side) (i : I) (e : Side) (j : I) (z : V I K) :
    unit d i e j z = atom d i (row e j z) := rfl

theorem sliding (s : Shape K) (d e : Side) (h : Clear P L) (k : Clear P N)
    (a : band K L) (b : band K N) :
    (readings P s d e L N).Test a b
      (push s d (P 0) a.val) (push s e (P 3) b.val) (middle P s e) (last P s e) := by
  have mul (x y : A I K) (z : V I K) : (x*y) z = x (y z) := rfl
  have add (x y : A I K) (z : V I K) : (x+y) z = x z + y z := rfl
  constructor <;> apply AddMonoidHom.ext <;> intro z <;>
    simp only [readings,mul,add,unit_apply,scan_apply,correction_apply]
  · rw [target _ _ _ ((h 0).zero _ _),map_add]
  · rw [untouched s d e (P.injective.ne (show (3:Fin 6) ≠ 0 by decide)) ((h 3).zero _ _)]
    rfl
  · rw [untouched s e d (P.injective.ne (show (0:Fin 6) ≠ 3 by decide)) ((k 0).zero _ _)]
    rfl
  · rw [target _ _ _ ((k 3).zero _ _),map_add]
  · rw [twice s _ _ _ _ ((h 3).vanish s e a),map_add]
  · rw [h.middle_eq]; rfl
  · rw [h.last_eq]; rfl
  · rw [k.middle_eq]; rfl
  · rw [k.last_eq]; rfl
  rw [last_twin,middle_twin,mul_add,map_add]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

def paired (P : Fin 6 ↪ I) (s : Shape K) (d e : Side) (L N : Set (Side × I)) :=
  (readings P s d e L N).product (readings P s d e L N)

theorem lifts (h : Clear P L) (k : Clear P N)
    (l : Supports s G d (P 0) L) (m : Supports s G e (P 3) N)
    {g f : G} (g₀ : acts (V I K) g = middle P s e) (f₀ : acts (V I K) f = last P s e) :
    Lifts (paired P s d e L N) g f (basis K L) (basis K N) := by
  intro a ha b hb
  obtain ⟨u,hu⟩ := l.on_basis ha
  obtain ⟨v,hv⟩ := m.on_basis hb
  refine ⟨u,v,?_⟩
  have eq (g : G) : both (V I K) (V I K) g = (acts (V I K) g,acts (V I K) g) := rfl
  rw [eq,eq v,eq g,eq f,hu,hv,g₀,f₀]
  exact (sliding P s d e h k a b).prod (sliding P s d e h k a b)


end QIso.Signed
