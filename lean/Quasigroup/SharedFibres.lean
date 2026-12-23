import Quasigroup.SharedCode

/-! Sum over candidate targets. Inside each fiber use just a bound on the number of possible new values. No bound is required at a label which is never realized. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}

def active (D : J → Ω → Prop) (H : Finset J) (e : Ω) := ∃ j ∈ H, D j e

def action (D : J → Ω → Prop) (H : Finset J) (f : Ω → A) (y : A) :=
  ∃ e, active D H e ∧ y = f e

theorem total (H : Finset J) (h : ∀ j, Few (D j) n f) :
    Few (active D H) (H.card*n) f := by
  unfold Few at h
  choose S b v using h
  refine ⟨H.biUnion S,card_biUnion_le_card_mul _ _ _ (fun j _ => b j),?_⟩
  rintro e ⟨j,a,u⟩
  exact mem_biUnion.mpr ⟨j,a,v j e u⟩

theorem Few.lift (h : Few R n f) (s : ∀ a, Few (fun e => R e ∧ f e = a) m g) :
    Few R (n*m) g := by
  obtain ⟨H,l,v⟩ := h
  obtain ⟨Y,u,t⟩ := (total H s).weaken (Nat.mul_le_mul_right m l)
  exact ⟨Y,u,fun e z => t e ⟨_,v e z,z,rfl⟩⟩

theorem Few.bounded (R : Ω → Prop) [Fintype A] (f : Ω → A) :
    Few R (Fintype.card A) f := ⟨univ,by simp,fun _ _ => mem_univ _⟩

theorem Narrow.pi [Fintype I] {V : I → Type i} {F : ∀ j, Ω → V j}
    (h : ∀ j, Narrow D k (F j)) :
    Narrow D (k*Fintype.card I) (fun e j => F j e) := by
  intro j
  rw [pow_mul]
  exact Few.pi (fun i => h i j)

theorem Narrow.lower {H : Type i} {L : Type j} {E : H → L → Prop}
    {a : Ω → L} {t : L → A} (u : J → Finset H) (b : ∀ j, (u j).card ≤ 2^r)
    (p : ∀ j e, D j e → active E (u j) (a e)) (v : Narrow E k t) :
    Narrow D (r+k) (fun e => t (a e)) := by
  intro j
  obtain ⟨S,l,m⟩ := total (u j) v
  rw [pow_add]
  exact ⟨S,l.trans (Nat.mul_le_mul_right _ (b j)),fun e z => m _ (p j e z)⟩

end QIso.Shared

