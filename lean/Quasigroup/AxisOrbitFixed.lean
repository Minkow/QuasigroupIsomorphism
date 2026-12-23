import Quasigroup.AxisOrbitIndex

/-! On any invariant set whose size is prime to q, commuting elements of exponent q have a simultaneous fixed point. In applications the set is a fibre of p-power size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open MulAction
variable {I : Type w} {s : I → G}

structure Common (s : I → G) (q : ℕ) : Prop where
  comm : ∀ i j, Commute (s i) (s j)
  exp : ∀ i, s i ^ q = 1

theorem Common.group (t : Common s q) : IsPGroup q (closure (Set.range s)) := by
  have all : ∀ x ∈ Set.range s, ∀ y ∈ Set.range s, x*y=y*x := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (t.comm i j).eq
  letI := closureCommGroupOfComm all
  rintro ⟨x,hx⟩
  refine ⟨1,?_⟩
  rw [pow_one]
  apply Subtype.ext
  change x^q = 1
  induction hx using Subgroup.closure_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact t.exp _
  | one => exact one_pow _
  | inv x _ h => rw [inv_pow,h,inv_one]
  | mul x y hx hy a b =>
    have e : Commute x y :=
      congrArg Subtype.val (mul_comm (⟨x,hx⟩ : closure (Set.range s)) ⟨y,hy⟩)
    rw [e.mul_pow,a,b,one_mul]

theorem Common.fixed [Fact q.Prime] {X : Type v} [MulAction G X] (t : Common s q)
    {E : Set X} (free : ¬ q ∣ Nat.card E)
    (st : ∀ i x, s i • x ∈ E ↔ x ∈ E) : ∃ x ∈ E, ∀ i, s i • x = x := by
  let A := closure (Set.range s)
  have h (g : G) (m : g ∈ A) : ∀ x, g • x ∈ E ↔ x ∈ E := by
    induction m using Subgroup.closure_induction with
    | mem g e => obtain ⟨i,rfl⟩ := e; exact st i
    | one => simp
    | inv g _ e => intro x; simpa using (e (g⁻¹ • x)).symm
    | mul g h _ _ a b => intro x; rw [mul_smul,a,b]
  letI : MulAction A E := {
    smul := fun g x => ⟨g.val • x.val,(h _ g.property _).mpr x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g.val k.val x.val) }
  obtain ⟨x,f⟩ := t.group.nonempty_fixed_point_of_prime_not_dvd_card E free
  exact ⟨x.val,x.property,fun i => congrArg Subtype.val
    (f (⟨s i,subset_closure (Set.mem_range_self i)⟩ : A))⟩

end QIso.AxisOrbit

