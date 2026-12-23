import Quasigroup.SteinbergTriangle

/-! Transport of the distinguished line to the pivot. An arbitrary path of signed interchanges reduces as it is read. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover
variable {e : N} {de : d ≠ e}

def transit (S : Finset N) {d e : N} (de : d ≠ e) (i : N) (x : G) : Prop :=
  (i = d ∧ E.platform S de x) ∨
  ∃ id' : i ≠ d, ∃ (t : Kˣ) (y : G), E.platform S de y ∧ x = E.turn id' t * y

theorem transit_base (hd : d ∈ S) (hi : i ∈ S) (hx : x ∈ E.base S i)
    (hy : E.transit S de i y) : E.transit S de i (x*y) := by
  rcases hy with ⟨h,hp⟩ | ⟨id',t,z,hp,rfl⟩
  · subst i
    exact .inl ⟨rfl,E.platform_base hx hp⟩
  refine .inr ⟨id',t,_,E.platform_base (E.turn_base_back hi hd id' t hx) hp,?_⟩
  simp [mul_assoc]

theorem transit_turn [Finite K] (he : e ∈ S) (hi : i ∈ S) (hj : j ∈ S) (ji : j ≠ i)
    (s : Kˣ) (hx : E.transit S de i x) : E.transit S de j (E.turn ji s * x) := by
  rcases hx with ⟨h,hp⟩ | ⟨id',t,y,hp,rfl⟩
  · subst i
    exact .inr ⟨ji,s,_,hp,rfl⟩
  by_cases jd : j = d
  · subst j
    rw [←mul_assoc,E.round_trip ji s t]
    exact .inl ⟨rfl,E.platform_diag he hi ji _ hp⟩
  rw [←mul_assoc,E.triangle ji id' jd s t,mul_assoc]
  exact .inr ⟨jd,s*t,_,E.platform_base (E.turn_mem hj hi jd id' ji s) hp,rfl⟩

theorem transit_entry (hx : E.transit S de i x) :
    ∃ t : Kˣ, E.π x • Special.axis K d = (Pi.single i (t:K) : N → K) := by
  rcases hx with ⟨h,s,y,hy,rfl⟩ | ⟨id',t,_,⟨s,y,hy,rfl⟩,rfl⟩
  · subst i
    exact ⟨s,E.platform_entry de s hy⟩
  exact ⟨t*s,by rw [map_mul,MulAction.mul_smul,E.platform_entry de s hy,E.point_turn]⟩

theorem transit_same (hx : E.transit S de d x) : E.platform S de x := by
  rcases hx with ⟨_,h⟩ | ⟨h,_⟩
  · exact h
  · exact (h rfl).elim

end Cover

end QIso.Steinberg

