import Supplement.Index.Incidence

/-!
# Point stabilizers in a short permutation action

Each stabilizer from a nonsingleton orbit occurs at least twice
because the translations commute. Double transitivity on nonzero
translations bounds the number of distinct stabilizers from below
as soon as one is nontrivial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
variable {U : Type u} [AddCommGroup U] {X : Type v} [AddAction U X]

def Active (U : Type u) [AddCommGroup U] {X : Type v} [AddAction U X] (x : X) :=
  ∃ v : U, v +ᵥ x ≠ x

def blocks (U : Type u) [AddCommGroup U] (X : Type v) [AddAction U X] : Set (Set U) :=
  {s | ∃ x : X, Active U x ∧ s = {u : U | u +ᵥ x = x}}

theorem block_pair (s : blocks U X) : ∃ f : Bool → X, Function.Injective f ∧
    ∀ i, s.val = {u : U | u +ᵥ f i = f i} := by
  obtain ⟨x,⟨v,h⟩,e⟩ := s.property
  let f (i : Bool) := if i then v +ᵥ x else x
  refine ⟨f,fun a b t => ?_,?_⟩
  · cases a <;> cases b
    · rfl
    · exact (h t.symm).elim
    · exact (h t).elim
    · rfl
  intro i
  cases i
  · exact e
  change s.val = {u : U | u +ᵥ v +ᵥ x = v +ᵥ x}
  rw [e]
  ext u
  change u +ᵥ x = x ↔ u +ᵥ v +ᵥ x = v +ᵥ x
  rw [vadd_vadd,add_comm,←vadd_vadd]
  exact ⟨congrArg (v +ᵥ ·),vadd_left_cancel v⟩

theorem block_count [Finite U] [Finite X] : 2 * Nat.card (blocks U X) ≤ Nat.card X := by
  choose f inj h using block_pair (U := U) (X := X)
  let j (a : Bool × blocks U X) := f a.2 a.1
  have k : Function.Injective j := by
    rintro ⟨i,s⟩ ⟨l,t⟩ e
    change f s i = f t l at e
    have b : s = t := Subtype.ext (by rw [h s i,h t l,e])
    subst t
    exact Prod.ext (inj s e) rfl
  have b : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  simpa only [Nat.card_prod,b] using Nat.card_le_card_of_injective _ k

theorem move_blocks [Finite U] (g : U ≃ U) (e : X ≃ X)
    (m : ∀ v : U, ∀ y : X, e (v +ᵥ y) = g v +ᵥ e y) :
    ∃ a : blocks U X ≃ blocks U X, ∀ s v, g v ∈ (a s).val ↔ v ∈ s.val := by
  have im (s : Set U) (v : U) : g v ∈ g '' s ↔ v ∈ s :=
    ⟨fun ⟨w,h,k⟩ => g.injective k ▸ h,fun h => ⟨v,h,rfl⟩⟩
  have well (s : blocks U X) : g '' s.val ∈ blocks U X := by
    obtain ⟨x,⟨w,n⟩,t⟩ := s.property
    refine ⟨e x,⟨g w,fun h => n (e.injective ((m _ _).trans h))⟩,?_⟩
    rw [t]
    ext u
    obtain ⟨v,rfl⟩ := g.surjective u
    rw [im]
    change v +ᵥ x = x ↔ g v +ᵥ e x = e x
    rw [←m,e.injective.eq_iff]
  let f (s : blocks U X) : blocks U X := ⟨g '' s.val,well s⟩
  have i : Function.Injective f :=
    fun _ _ t => Subtype.ext (Set.image_injective.mpr g.injective (congrArg Subtype.val t))
  refine ⟨Equiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩,fun s v => ?_⟩
  exact im _ _

end QIso.Supplement.Index.Linear

/-!
# The single regular orbit below twice the number of directions

In a short action the moving points are free. Two distinct free
orbits would already exceed the degree bound.
-/
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
variable {U : Type u} [AddCommGroup U] {X : Type v} [AddAction U X]

def Double (U : Type u) [AddCommGroup U] (X : Type v) [AddAction U X] : Prop :=
  ∀ a b c d : U, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ b → c ≠ d →
    ∃ (g : U ≃ U) (e : X ≃ X), g a = c ∧ g b = d ∧
      ∀ v : U, ∀ y : X, e (v +ᵥ y) = g v +ᵥ e y

variable [Finite U] [Finite X] (h : Double U X) (short : Nat.card X < 2*(Nat.card U-1))

include h short

theorem free {x : X} (m : Active U x) {a : U} (na : a ≠ 0) : a +ᵥ x ≠ x := by
  intro z
  obtain ⟨b,k⟩ := m
  have nb : b ≠ 0 := by rintro rfl; exact k (zero_vadd _ _)
  have ab : a ≠ b := fun t => k (t ▸ z)
  let I := {v : U // v ≠ 0}
  let R (i : I) (s : blocks U X) := i.val ∈ s.val
  let S : blocks U X := ⟨{u : U | u +ᵥ x = x},x,⟨b,k⟩,rfl⟩
  have d : Nat.card I ≤ Nat.card (blocks U X) := by
    refine incidence R (i₀ := ⟨a,na⟩) (j₀ := ⟨b,nb⟩) (b₀ := S) z k ?_
    intro i j ij
    obtain ⟨g,e,t,l,q⟩ := h a b i.val j.val na nb i.property j.property ab
      (mt Subtype.ext ij)
    obtain ⟨f,p⟩ := move_blocks g e q
    refine ⟨f,fun s => ?_⟩
    unfold R
    rw [←t,←l]
    exact ⟨p _ _,p _ _⟩
  have eq : Nat.card I = Nat.card U-1 := by
    letI := Fintype.ofFinite U
    unfold I
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun z : U => z = 0)]
    simp
  rw [eq] at d
  exact short.not_ge ((Nat.mul_le_mul_left 2 d).trans block_count)

theorem unique {x : X} (m : Active U x) :
    Function.Injective fun a : U => a +ᵥ x := by
  intro a b e
  change a +ᵥ x = b +ᵥ x at e
  by_contra n
  apply free h short m (sub_ne_zero.mpr n)
  rw [sub_eq_neg_add,←vadd_vadd,e,neg_vadd_vadd]

theorem single {x y : X} (m : Active U x) (n : Active U y) : ∃ a : U, a +ᵥ x = y := by
  by_contra! t
  have apart (a b : U) : a +ᵥ x ≠ b +ᵥ y := by
    intro e
    exact t (a-b) (by rw [sub_eq_neg_add,←vadd_vadd,e,neg_vadd_vadd])
  let f : U ⊕ U → X := Sum.elim (· +ᵥ x) (· +ᵥ y)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (unique h short m e)
    · exact (apart a b e).elim
    · exact (apart b a e.symm).elim
    exact congrArg Sum.inr (unique h short n e)
  have d := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_sum] at d
  omega

end QIso.Supplement.Index.Linear
