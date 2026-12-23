import Quasigroup.BatchWalkSolve
import Quasigroup.OutlinePaint

/-! Use the action on the actual source row as the entire initial track. No root images have to be guessed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Fintype β] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
variable (P : Table α) (Q : Table β) (w : Follow.Ink δ) (i : α → δ) (j : β → δ)
    (X : Set α) (ρ : G →* Perm ↥X) (e : α ≃ β) (L : List G)

def track : Track G ↥X ↥X where
  out := some (1,L)
  maps := {
    act := fun g _ => ρ g
    triple := by
      rintro a b c _ _ _ _ _ rfl x y h
      change ρ c x = ρ b y at h
      change ρ (a*b⁻¹*c) x = ρ a y
      rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,h,Perm.inv_apply_self]
  }

def inRow : ↥X → α := Subtype.val
def outRow : ↥X → β := fun x => e x.val

omit [Fintype α] [Fintype β] in
theorem ranges : Set.range (inRow X) = X ∧ Set.range (outRow X e) = e '' X :=
  ⟨Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩,Set.ext fun _ => ⟨fun ⟨x,h⟩ => ⟨_,x.property,h⟩,
    fun ⟨x,t,h⟩ => ⟨⟨x,t⟩,h⟩⟩⟩

omit [Fintype α] [Fintype β] in
theorem exact_track (g : G) (f : α → β) :
    (track X ρ L).Binds g (inRow X) (outRow X e) f ↔
      g ∈ groupOf L ∧ ∀ x : ↥X, e (ρ g x).val = f x.val := by
  change (∃ _ : (1:G)⁻¹*g ∈ groupOf L, ∀ x : ↥X, e (ρ g x).val = f x.val) ↔ _
  rw [inv_one,one_mul,exists_prop]

def Reads (g : G) := ∃ f, RowMap P Q X (e '' X) f ∧
  (∀ x : ↥X, e (ρ g x).val = f x.val) ∧
    Respects (source w i) (target w j) f (P.gen X)

omit [Fintype α] [Fintype β] in
theorem reads (g : G) :
    (∃ f, Track.Good P Q (inRow X) (outRow X e) (sourceTag w ∘ i)
      (targetTag w ∘ j) (track X ρ L) g f) ↔ g ∈ groupOf L ∧ Reads P Q w i j X ρ e g := by
  simp only [Track.Good,exact_track,(ranges X e).1,(ranges X e).2]
  constructor
  · rintro ⟨f,⟨h,t⟩,p,s⟩
    exact ⟨h,f,p,t,fun _ x u => s (u 0)⟩
  rintro ⟨h,f,p,t,s⟩
  exact ⟨f,⟨h,t⟩,p,fun x u => s () (fun _ => x) (fun _ => u)⟩

end QIso.FibreRead

