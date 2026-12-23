import Quasigroup.Congruence
import Mathlib.Algebra.Ring.Subring.Basic

/-! Work in the actual star-closed joint commutant. An isometric
intertwiner automatically handles the adjoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} [Ring R] [StarRing R] {ι : Type v}
    {X Y Z : ι → R} {a b : Rˣ}

def adj (X : ι → R) := fun i => star (X i)
theorem adj_adj (X : ι → R) : adj (adj X) = X := by ext; simp [adj]

def Both (X Y : ι → R) (a : Rˣ) :=
  Intertwines X Y a ∧ Intertwines (adj X) (adj Y) a

theorem Both.inv (h : Both X Y a) : Both Y X a⁻¹ :=
  ⟨intertwine_inv h.1,intertwine_inv h.2⟩

theorem Both.mul (h : Both Y Z a) (t : Both X Y b) : Both X Z (a*b) :=
  ⟨intertwine_mul h.1 t.1,intertwine_mul h.2 t.2⟩

theorem Both.adjoint (h : Both X Y a) : Both (adj X) (adj Y) a :=
  ⟨h.2,by rw [adj_adj,adj_adj]; exact h.1⟩

theorem both_of_isometry (e : Intertwines X Y a) (ok : norm a = 1) : Both X Y a := by
  have inv : star (a:R) = (↑a⁻¹:R) := left_inv_eq_right_inv ok (Units.mul_inv a)
  have ht : Intertwines (adj Y) (adj X) a⁻¹ := by
    intro i
    have z := congrArg star (e i)
    simp only [star_mul,inv] at z
    exact z.symm
  exact ⟨e,inv_inv a ▸ intertwine_inv ht⟩

def central (X : ι → R) : Subring R :=
  Subring.centralizer (Set.range X ∪ Set.range (adj X))

theorem central_iff (X : ι → R) (z : R) : z ∈ central X ↔
    (∀ i, z * X i = X i * z) ∧ (∀ i, z * adj X i = adj X i * z) := by
  rw [central,Subring.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun i => (h _ (.inl (Set.mem_range_self i))).symm,
      fun i => (h _ (.inr (Set.mem_range_self i))).symm⟩
  rintro ⟨h,t⟩ _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (h i).symm
  exact (t i).symm

theorem central_star (X : ι → R) (z : R) (h : z ∈ central X) : star z ∈ central X := by
  rw [central_iff] at h ⊢
  constructor
  · intro i
    have e := congrArg star (h.2 i)
    simp only [star_mul,adj,star_star] at e
    exact e.symm
  intro i
  have e := congrArg star (h.1 i)
  simp only [star_mul] at e
  exact e.symm

instance (X : ι → R) : StarRing ↥(central X) where
  star z := ⟨star z.val,central_star X _ z.property⟩
  star_involutive z := Subtype.ext (star_star z.val)
  star_add z w := Subtype.ext (star_add z.val w.val)
  star_mul z w := Subtype.ext (star_mul z.val w.val)

def includeUnit (X : ι → R) := Units.map (central X).subtype.toMonoidHom

theorem included (X : ι → R) (x : (central X)ˣ) : Both X X (includeUnit X x) :=
  (central_iff X _).mp x.val.property

def inside (h : Both X X a) : (central X)ˣ where
  val := ⟨_,(central_iff X _).mpr h⟩
  inv := ⟨_,(central_iff X _).mpr h.inv⟩
  val_inv := Subtype.ext (Units.mul_inv a)
  inv_val := Subtype.ext (Units.inv_mul a)

theorem back (h : Both X X a) : includeUnit X (inside h) = a := Units.ext rfl

def target (h : Both X Y a) : central X :=
  ⟨norm a,(central_iff X _).mpr
    ⟨norm_commutes h.1 h.2,norm_commutes h.adjoint.1 h.adjoint.2⟩⟩

theorem self_adjoint (h : Both X Y a) : star (target h) = target h :=
  Subtype.ext (norm_self a)

end QIso.Congruence
