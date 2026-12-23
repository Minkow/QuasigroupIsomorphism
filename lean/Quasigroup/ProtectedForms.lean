import Quasigroup.IsometricCongruence
import Quasigroup.ImageIntersection

/-! Static forms and prescribed fixed vectors describe the ambient
group. Only the remaining entries change with the target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Glue Gluing Module Pairing
universe u v w t i j r
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type i} {σ : Type j} {δ : Type t} {G : Type w} [Group G]
    {M : Type r} [AddCommGroup M] [DistribMulAction G M]

structure Frame (k V σ δ : Type*) [Field k] [AddCommGroup V] [Module k V] where
  J : Pairing k V
  fixed : Forms k V δ
  pins : σ → V

namespace Frame
variable (D : Frame k V σ δ)

theorem back (g : (End k V)ˣ) (x : V) : g.val ((g⁻¹).val x) = x := by
  rw [← End.mul_apply,Units.mul_inv,End.one_apply]

def group : Subgroup (End k V)ˣ where
  carrier := {g | Vector.actual D.J D.fixed D.fixed D.pins D.pins g}
  one_mem' := ⟨⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
    exact ⟨⟨fun x y => (a _ _).trans (d x y),fun i x y => (e i x y).trans (b _ _ _)⟩,
      fun j => (congrArg g.val (f j)).trans (c j)⟩
  inv_mem' := by
    rintro g ⟨⟨a,b⟩,c⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x y
      simpa only [back] using (a ((g⁻¹).val x) ((g⁻¹).val y)).symm
    · intro j x y
      simpa only [back] using (b j ((g⁻¹).val x) ((g⁻¹).val y)).symm
    intro j
    have e := congrArg (g⁻¹).val (c j)
    rw [← End.mul_apply,Units.inv_mul,End.one_apply] at e
    exact e.symm

def append (A : Forms k V ι) : Forms k V (δ ⊕ ι) := Sum.elim D.fixed A

def test (A B : Forms k V ι) (g : (End k V)ˣ) :=
  g ∈ D.group ∧ ∀ i x y, A i x y = B i (g.val x) (g.val y)

theorem compare (A B : Forms k V ι) (g : (End k V)ˣ) :
    D.test A B g ↔ Vector.actual D.J (D.append A) (D.append B) D.pins D.pins g := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,t⟩
    refine ⟨⟨a,?_⟩,c⟩
    rintro (i|i)
    · exact b i
    exact t i
  rintro ⟨⟨a,b⟩,c⟩
  exact ⟨⟨⟨a,fun i => b (.inl i)⟩,c⟩,fun i => b (.inr i)⟩

variable [Finite k] [FiniteDimensional k V]

def raw (A B : Forms k V ι) : {r : Reply (End k V)ˣ // r.Correct (D.test A B)} :=
  let r := isometricCongruence D.J (D.append A) (D.append B) D.pins D.pins
  ⟨r.val,fun x => (D.compare A B x).trans (r.property x)⟩

theorem finite : Finite (End k V)ˣ := by
  letI : Finite V := Module.finite_of_finite k
  exact Finite.of_injective (fun g => ((g : (End k V)ˣ).val : V → V)) (fun _ _ e =>
    Units.ext (LinearMap.ext (congrFun e)))

def restrict (ρ : G →* (End k V)ˣ) (faith : Function.Injective ρ)
    (b : ℕ) (low : ρ.range.relIndex D.group ≤ b) (A B : Forms k V ι) :
    {r : Reply G // r.Correct (fun g => D.test A B (ρ g))} := by
  letI := finite (k := k) (V := V)
  exact ⟨_,Reply.image_correct faith (D.raw A B).property (fun _ h => h.1) low⟩

end Frame
end QIso.Congruence
