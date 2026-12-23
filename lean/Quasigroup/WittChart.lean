import Quasigroup.WittRestrict
import Quasigroup.WittJoin

/-! Coordinates recovered after a prescribed number of steps. The stored pairing is linear in its first argument, reversing the convention of Form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} {n : ℕ}
set_option maxHeartbeats 480000


structure Chart (O : Model K X) (n : ℕ) where
  I : Type v
  [index : Fintype I]
  W : Type v
  [group : AddCommGroup W]
  [space : Module K W]
  [finite : Finite W]
  size : Fintype.card I = n
  b : X ≃ₗ[K] V I K × W
  L : W → W → K
  u : W → K
  zero : ∀ y, L 0 y = 0
  reg : ∀ x, (∀ y, L x y = 0) → x = 0
  value : ∀ x y, O.B y x = O.s.form (b x).1 (b y).1 + L (b x).2 (b y).2
  mark : O.marked = true → ∀ x, O.q x = singular (b x).1 + u (b x).2

attribute [instance] Chart.index Chart.group Chart.space Chart.finite

def blank [Finite X] (O : Model K X) : Chart O 0 where
  I := PEmpty.{v+1}
  W := X
  size := Fintype.card_pempty
  b := by
    letI : Unique (V PEmpty.{v+1} K) := ⟨⟨0⟩,fun _ => Prod.ext (funext fun z => PEmpty.elim z)
      (funext fun z => PEmpty.elim z)⟩
    exact LinearEquiv.uniqueProd.symm
  L x y := O.B y x
  u := O.q
  zero := O.B.zero_right
  reg := O.B.right_reg
  value x y := by simp [Shape.form,Shape.half,dotProduct]; rfl
  mark _ x := by simp [singular,dotProduct]; rfl

variable (P : Pair O) (C : Chart P.residual n)

def extend : X ≃ₗ[K] (V (Option C.I) K × C.W) :=
  (P.part.split.symm.trans ((LinearEquiv.refl K _).prodCongr C.b)).trans combine

theorem extend_eq (a : K × K) (x : P.part.rest) :
    extend P C (P.part.split (a,x)) = (insert a (C.b x).1,(C.b x).2) := by
  rw [extend,LinearEquiv.trans_apply,LinearEquiv.trans_apply,P.part.split.symm_apply_apply]
  rfl

def step : Chart O (n+1) where
  I := Option C.I
  W := C.W
  size := by rw [Fintype.card_option,C.size]
  b := extend P C
  L := C.L
  u := C.u
  zero := C.zero
  reg := C.reg
  value x y := by
    obtain ⟨⟨a,x⟩,rfl⟩ := P.part.split.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := P.part.split.surjective y
    rw [extend_eq,extend_eq,P.part.separate]
    change Pair.plane O.s b a + P.residual.B y x =
      O.s.form (insert a (C.b x).1) (insert b (C.b y).1) + C.L (C.b x).2 (C.b y).2
    rw [C.value,pairing,add_assoc]
    rfl
  mark t x := by
    obtain ⟨⟨a,x⟩,rfl⟩ := P.part.split.surjective x
    rw [extend_eq,P.split_q t,C.mark t]
    change a.1 * a.2 + _ = singular (insert a (C.b x).1) + C.u (C.b x).2
    rw [refinement,add_assoc]

end QIso.Polar

