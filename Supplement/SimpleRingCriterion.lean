import Supplement.FiniteDensity
import Quasigroup.CliffordCommonVector

/-!
# Simple rings inside a primitive additive representation

A faithful simple module suffices. In the finite case the regular left
module embeds in a finite power of that module. A complement of a proper
two-sided ideal annihilates the ideal on its left.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module Clifford
universe v w
variable {R : Type v} [Ring R] {V : Type w} [AddCommGroup V] [Module R V]

def Simple (R : Type v) [Ring R] : Prop :=
  ∀ I : Submodule R R, (∀ a ∈ I, ∀ b : R, a*b ∈ I) → I = ⊥ ∨ I = ⊤

def Faithful (R : Type v) [Ring R] (V : Type w) [AddCommGroup V] [Module R V] :=
  ∀ a : R, (∀ x : V, a • x = 0) → a = 0

theorem Simple.faithful (s : Simple R) (V : Type w) [AddCommGroup V] [Module R V]
    [Nontrivial V] : Faithful R V := by
  let I : Submodule R R := {
    carrier := {a | ∀ x : V, a • x = 0}
    zero_mem' := fun _ => zero_smul _ _
    add_mem' := fun {a b} h k x => by rw [add_smul,h x,k x,add_zero]
    smul_mem' := fun c a h x => by rw [smul_eq_mul,mul_smul,h x,smul_zero] }
  have right (a : R) (ha : a ∈ I) (b : R) : a*b ∈ I := by
    intro x
    rw [mul_smul,ha _]
  have bot := (s I right).resolve_right (fun e => by
    obtain ⟨x,n⟩ := exists_ne (0 : V)
    have o : (1 : R) ∈ I := by rw [e]; trivial
    exact n ((one_smul R x).symm.trans (o x)))
  intro a h
  exact (show a ∈ (⊥ : Submodule R R) from bot ▸ (show a ∈ I from h))

theorem regular_semisimple [Finite V] [IsSimpleModule R V] (f : Faithful R V) :
    IsSemisimpleModule R R := by
  let i := LinearMap.toSpanSingleton R (V → V) (fun x => x)
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro r h
    exact f r (congrFun h)
  let e := LinearEquiv.ofInjective i inj
  exact e.isSemisimpleModule_iff.mpr inferInstance

theorem simple_of_copy [Finite V] [IsSimpleModule R V] (f : Faithful R V) : Simple R := by
  haveI := regular_semisimple f
  intro I right
  obtain ⟨B,h⟩ := exists_isCompl I
  by_cases b : B = ⊥
  · right
    rw [b] at h
    simpa using h.sup_eq_top
  left
  obtain ⟨r,hr,nr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  obtain ⟨x,nx⟩ : ∃ x : V, r • x ≠ 0 := not_forall.mp (fun z => nr (f r z))
  apply bot_unique
  intro i hi
  apply f
  intro y
  obtain ⟨a,e⟩ := IsSimpleModule.toSpanSingleton_surjective R nx y
  have t : (i*a)*r ∈ I ⊓ B := ⟨right _ (right _ hi a) r,B.smul_mem _ hr⟩
  rw [h.inf_eq_bot,Submodule.mem_bot] at t
  change a • r • x = y at e
  rw [←e,←mul_smul,←mul_smul,t,zero_smul]

theorem simple_of_motion {G : Type v} [Group G] [Nontrivial V] [Finite V]
    (A : Motion G R V) (irr : A.Irreducible) (prim : A.Primitive) (faith : Faithful R V) :
    Simple R := by
  obtain ⟨S,m⟩ := IsAtomic.exists_atom (Submodule R V)
  letI : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr m
  apply simple_of_copy (V := S)
  intro r h
  apply faith
  intro x
  by_contra nz
  obtain ⟨y,hy,n⟩ := A.detects_operator irr prim S m.ne_bot nz
  exact n (congrArg Subtype.val (h ⟨y,hy⟩))

def Simple.commutingField (s : Simple R) [Finite R] [Nontrivial R]
    (comm : ∀ a b : R, a*b = b*a) : Field R := by
  haveI : NoZeroDivisors R := by
    refine ⟨fun {a b} h => ?_⟩
    let I : Submodule R R := LinearMap.ker (LinearMap.toSpanSingleton R R b)
    have r (x : R) (hx : x ∈ I) (y : R) : x*y ∈ I := by
      change x*b = 0 at hx
      change x*y*b = 0
      rw [comm x y,mul_assoc,hx,mul_zero]
    rcases s I r with e|e
    · left
      exact (show a ∈ (⊥ : Submodule R R) from e ▸ (show a ∈ I from h))
    right
    have w : (1 : R) ∈ I := by rw [e]; trivial
    exact (one_mul b).symm.trans w
  letI : Fintype R := Fintype.ofFinite R
  letI := NoZeroDivisors.to_isDomain R
  letI := Fintype.divisionRingOfIsDomain R
  exact littleWedderburn R

end QIso.Supplement.Matrix
