import Quasigroup.ExplicitPositionResult

/-! Assemble vector and covector supports for independent factors before imposing any coupled subgroup. The common arity uses a maximum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {H : I → Type w} [∀ i, Group (H i)]
    {C : Type w} [Group C] {X : Type z} {Z : Type t} {d a s : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

def Supported [MulAction C X] (B : Axis.{u}) (ρ : C →* AddAut B.V) (s : ℕ) (x : X) :=
  ∃ (v : Fin s → B.V) (f : Fin s → (dual B).V), ∀ g : C,
    (∀ j, ρ g (v j) = v j) →
    (∀ j, contragredient B (ρ g) (f j) = f j) → g • x = x

def pad (B : Axis.{u}) (v : Fin s → B.V) (f : Fin s → (dual B).V) (a : ℕ) :
    (b : Bool) → Fin (a+1) → (oriented B b).V
  | false => SmallIndex.pad _ v
  | true => SmallIndex.pad _ f

def joint (A : I → Axis.{u}) (ρ : ∀ i, H i →* AddAut (A i).V) :
    (∀ i, H i) →* Changes A where
  toFun g i := ρ i (g i)
  map_one' := funext fun i => map_one (ρ i)
  map_mul' _ _ := funext fun i => map_mul (ρ i) _ _

theorem joint_inj (ρ : ∀ i, H i →* AddAut (A i).V) (h : ∀ i, Function.Injective (ρ i)) :
    Function.Injective (joint A ρ) :=
  fun _ _ e => funext fun i => h i (congrFun e i)

variable [MulAction (∀ i, H i) X]
def along (H : I → Type w) [∀ i, Group (H i)] (X : Type z) [MulAction (∀ i, H i) X]
    (i : I) := MulAction.compHom X (MonoidHom.mulSingle H i)

variable [Fintype I]

def factors (ρ : ∀ i, H i →* AddAut (A i).V) (inj : ∀ i, Function.Injective (ρ i))
    (k : I → ℕ) (room : ∀ i, k i ≤ a+1)
    (each : ∀ (x : X) (i : I), letI := along H X i
      Supported (A i) (ρ i) (k i) x) :
    Model (∀ i, H i) X A a where
  rep := joint A ρ
  inj := joint_inj ρ inj
  supports x := by
    have h (i : I) : ∃ (v : Fin (k i) → (A i).V) (f : Fin (k i) → (dual (A i)).V),
        ∀ g : H i, (∀ j, ρ i g (v j) = v j) →
          (∀ j, contragredient (A i) (ρ i g) (f j) = f j) → Pi.mulSingle i g • x = x :=
      each x i
    choose v f fix using h
    let y : Points A a := fun j => pad (A j.1.1) (v j.1.1) (f j.1.1) a j.1.2 j.2
    refine ⟨y,fun g hg => ?_⟩
    apply Subgroup.pi_mem_of_mulSingle_mem (H := MulAction.stabilizer _ x) g
    intro i
    apply fix i
    · intro j
      have q := congrFun hg ((i,false),Fin.castLE (room i) j)
      change ρ i (g i) (SmallIndex.pad (a+1) (v i) _) = SmallIndex.pad (a+1) (v i) _ at q
      rwa [SmallIndex.unpad] at q
    intro j
    have q := congrFun hg ((i,true),Fin.castLE (room i) j)
    change contragredient (A i) (ρ i (g i)) (SmallIndex.pad (a+1) (f i) _) =
      SmallIndex.pad (a+1) (f i) _ at q
    rwa [SmallIndex.unpad] at q

end QIso.ExplicitPosition

