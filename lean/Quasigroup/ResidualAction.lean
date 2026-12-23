import Quasigroup.Survivors

/-! A genuine linear representation and crossed homomorphism on the
projected subgroup. No choices of lifts are assumed to multiply. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module
namespace Laws
variable (U : Laws N L) (S : Slots N p) [DecidableEq I] [DecidableEq J] (a : ℕ)

theorem rep (b : U.answer S a) : ∃ g, π g = b.val ∧ U.err g ∈ Clear L a := by
  obtain ⟨g,h,e⟩ := b.property
  exact ⟨g,e,h⟩

def choose (b : U.answer S a) := (U.rep S a b).choose

theorem chosen (b : U.answer S a) : π (U.choose S a b) = b.val :=
  (U.rep S a b).choose_spec.1

theorem clean_chosen (b : U.answer S a) : U.err (U.choose S a b) ∈ Clear L a :=
  (U.rep S a b).choose_spec.2

def rho (g : G) : End (ZMod p) (Rest L a) := ((U.motion S g).restrict a).down

theorem rho_id : U.rho S a 1 = LinearMap.id :=
  ((U.motion S 1).restrict a).id U.on_id

theorem rho_mul (g h : G) : U.rho S a (g*h) = (U.rho S a g).comp (U.rho S a h) :=
  Preserves.comp ((U.motion S g).restrict _) ((U.motion S h).restrict _)
    ((U.motion S _).restrict _) (U.on_mul g h)

theorem rho_independent {g h : G} (e : π g = π h) : U.rho S a g = U.rho S a h := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx,rfl⟩ := representative _ _ y
  unfold rho
  rw [Preserves.apply,Preserves.apply,equal_cls,U.descends e]

def representation : U.answer S a →* End (ZMod p) (Rest L a) where
  toFun b := U.rho S a (U.choose S a b)
  map_one' := by
    rw [U.rho_independent S a (g := U.choose S a 1) (h := 1) (by rw [U.chosen,map_one]; rfl)]
    exact U.rho_id S a
  map_mul' b c := by
    have eq : π (U.choose S a (b*c)) = π (U.choose S a b * U.choose S a c) := by
      rw [map_mul,U.chosen,U.chosen,U.chosen]; rfl
    rw [U.rho_independent S a eq]
    exact U.rho_mul S a _ _

def value (b : U.answer S a) : Rest L a :=
  cls _ _ (U.err (U.choose S a b)) (U.clean_chosen S a b)

theorem value_at (b : U.answer S a) {g : G} (h : π g = b.val) :
    (U.value S a b).val = (Image L).mkQ (U.err g) := by
  letI := U.act
  have e := U.layer.lift_independent ((U.chosen S a b).trans h.symm)
  rw [U.patch_err,U.patch_err] at e
  exact e

theorem cocycle (b c : U.answer S a) :
    U.value S a (b*c) = U.value S a b + U.representation S a b (U.value S a c) := by
  have e : π (U.choose S a b * U.choose S a c) = (b*c).val := by
    rw [map_mul,U.chosen,U.chosen]; rfl
  apply Subtype.ext
  rw [U.value_at S a _ e,U.law,map_add]
  rfl

theorem triple (b c d : U.answer S a)
    (test : ∀ x ∈ Clear L a, (Image L).mkQ (Gluing.triple
      (U.onD (U.choose S a b)) (U.onD (U.choose S a c)) (U.onD (U.choose S a d)) x) = 0) :
    (U.representation S a b - 1) * (U.representation S a c - 1) *
      (U.representation S a d - 1) = 0 := by
  have e := Preserves.third ((U.motion S (U.choose S a b)).restrict a)
    ((U.motion S (U.choose S a c)).restrict a) ((U.motion S (U.choose S a d)).restrict a) test
  exact e

end Laws
end QIso.Glue.Active
