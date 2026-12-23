import Quasigroup.LocalRows

/-! Extension by one multiplication round. Only the two-valued
equality relation on points and ordered pairs is transported. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Grow
open Set
universe u v w t
variable {α : Type u} {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}
    {P : Table α} {Q : Table β} {X A : Set α} {B : Set β} {f : α → β}

abbrev Letter (A : Set α) := ↥A ⊕ (↥A × ↥A)

def read (Q : Table β) (f : α → β) : Letter A → β
  | .inl x => f x.val
  | .inr (x,y) => Q.mul (f x.val) (f y.val)

def more (P : Table α) (A : Set α) := range (read (A := A) P id)

theorem old (P : Table α) (A : Set α) : A ⊆ more P A :=
  fun x hx => ⟨.inl ⟨x,hx⟩,rfl⟩

theorem both (P : Table α) {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    P.mul x y ∈ more P A :=
  ⟨.inr (⟨x,hx⟩,⟨y,hy⟩),rfl⟩

theorem lower (hc : P.Closed X) (h : A ⊆ X) : more P A ⊆ X := by
  rintro _ ⟨x,rfl⟩
  rcases x with x|⟨x,y⟩
  · exact h x.property
  exact hc (h x.property) (h y.property)

def agrees (P : Table α) (Q : Table β) (f : α → β) (A : Set α) :=
  ∀ x y : Letter A, read P id x = read P id y ↔ read Q f x = read Q f y

def lift (P : Table α) (Q : Table β) (f : α → β) (A : Set α) (z : α) :=
  if hz : z ∈ more P A then read Q f (Classical.choose hz) else f z

theorem eval (h : agrees P Q f A) (x : Letter A) :
    lift P Q f A (read P id x) = read Q f x := by
  have hz : read P id x ∈ more P A := ⟨x,rfl⟩
  unfold lift
  rw [dif_pos hz]
  exact (h _ _).mp (Classical.choose_spec hz)

theorem keep (h : agrees P Q f A) : EqOn (lift P Q f A) f A :=
  fun x hx => eval h (.inl ⟨x,hx⟩)

theorem multiply (h : agrees P Q f A) {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    lift P Q f A (P.mul x y) = Q.mul (f x) (f y) :=
  eval h (.inr (⟨x,hx⟩,⟨y,hy⟩))

theorem image_eq (Q : Table β) (t : BijOn f A B) :
    range (read (A := A) Q f) = more Q B := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    rcases x with x|⟨x,y⟩
    · exact old Q B (t.mapsTo x.property)
    exact both Q (t.mapsTo x.property) (t.mapsTo y.property)
  rintro _ ⟨x,rfl⟩
  rcases x with x|⟨x,y⟩
  · obtain ⟨a,ha,e⟩ := t.surjOn x.property
    exact ⟨.inl ⟨a,ha⟩,e⟩
  obtain ⟨a,ha,e⟩ := t.surjOn x.property
  obtain ⟨b,hb,g⟩ := t.surjOn y.property
  exact ⟨.inr (⟨a,ha⟩,⟨b,hb⟩),congrArg₂ Q.mul e g⟩

theorem bijective (h : agrees P Q f A) (t : BijOn f A B) :
    BijOn (lift P Q f A) (more P A) (more Q B) := by
  rw [← image_eq Q t]
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨x,(eval h x).symm⟩
  constructor
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
    rw [eval h,eval h] at eq
    exact (h x y).mpr eq
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,eval h x⟩

end QIso.Glue.Grow
