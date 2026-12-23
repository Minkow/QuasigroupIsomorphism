import Quasigroup.AxisScreenMeasure

/-! Use only small abelian representations on the projected stabilizer to count conjugates. On the slot itself, require the triple test after pullback through a primary kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScreen
open Subgroup AxisRank AxisOrbit Cross
universe u v w
variable {G W B : Type u} [Group G] [Group W] [Group B]
    {p l q d a r h b : ℕ} {s : Fin 3 → G}
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 15400
set_option synthInstance.maxHeartbeats 190000

def Thin (t : Fin 3 → W) (l d r : ℕ) :=
  ∀ {A : Type u} [AddCommGroup A] [Finite A] {e : ℕ},
    Nat.card A = l^e → Nat.card A ≤ 2^d → ∀ ρ : Rep W A,
      ∀ i, moved (act ρ (t i)) ^ r ≤ Nat.card A ^ 2

def Primary (t : Fin 3 → W) (l q p a : ℕ) :=
  ∀ {Y : Type u} [Group Y] [Finite Y] (π : Y →* W),
    Function.Surjective π → IsPGroup l π.ker →
    ∀ u : Fin 3 → Y, Common u q → (∀ i, π (u i) = t i) → Screen.{u,u} u p a

structure Fits (t : Fin 3 → W) (l q p d a r : ℕ) : Prop where
  thin : Thin t l d r
  primary : Primary t l q p a

def Placed (J : Subgroup W) (t : Fin 3 → W) (l q p d a r : ℕ) : Prop :=
  ∃ v : Fin 3 → J, (∀ i, (v i).val = t i) ∧ Fits v l q p d a r

def Wide (t : Fin 3 → W) (l q p d a r h : ℕ) : Prop :=
  ∃ (Y : Type u) (_ : Finite Y) (_ : Nonempty Y) (f : Y → W),
    ∀ J : Subgroup W, J.index ≤ 2^d →
      draws Y (fun y => Placed J (turn t (f y)) l q p d a r) h

variable (π : G →* W) (H : Subgroup G)

def restrict : H →* H.map π :=
  (π.comp H.subtype).codRestrict (H.map π) (fun x => ⟨x.val,x.property,rfl⟩)

theorem onto : Function.Surjective (restrict π H) := by
  rintro ⟨_,x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩

theorem exact_ker : (restrict π H).ker = π.ker.subgroupOf H := by
  ext g
  exact ⟨fun e => congrArg Subtype.val (MonoidHom.mem_ker.mp e),
    fun e => MonoidHom.mem_ker.mpr (Subtype.ext e)⟩

theorem restricted (pg : IsPGroup l π.ker) : IsPGroup l (restrict π H).ker := by
  rw [exact_ker]
  intro x
  obtain ⟨n,h⟩ := pg ⟨x.val.val,x.property⟩
  exact ⟨n,Subtype.ext (Subtype.ext (congrArg (fun y : π.ker => y.val) h))⟩

end QIso.AxisScreen

