import Quasigroup.SLRootFamily

/-! Embed the special linear group on an individual block. The
proof uses its elementary generators, so no determinant identity
for dependent block sums is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
  {J : I → Type w} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {i j : I}

attribute [local instance] action

abbrev Local (K : Type u) [Field K] (J : I → Type w)
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (i : I) := SpecialLinearGroup (J i) K

def On (i : I) (a : Local K J i) (g : GroupOf K J) :=
  (∀ x : Space K J, (g • x) i = a.val *ᵥ x i) ∧
  ∀ (x : Space K J) j, j ≠ i → (g • x) j = x j

namespace On
variable {a b : Local K J i} {g h : GroupOf K J}

theorem unique (x : On i a g) (y : On i a h) : g = h := by
  apply faith
  apply Units.ext
  apply DFunLike.ext
  intro v
  rw [rep_apply,rep_apply]
  funext r
  by_cases e : r = i
  · subst r
    rw [x.1,y.1]
  rw [x.2 _ _ e,y.2 _ _ e]

theorem one : On (J := J) (K := K) i 1 1 := by
  constructor
  · intro x
    rw [one_smul,SpecialLinearGroup.coe_one,one_mulVec]
  intro x j _
  rw [one_smul]

theorem mul (x : On i a g) (y : On i b h) : On i (a*b) (g*h) := by
  constructor
  · intro v
    rw [MulAction.mul_smul,x.1,y.1,mulVec_mulVec,SpecialLinearGroup.coe_mul]
  intro v j e
  rw [MulAction.mul_smul,x.2 _ _ e,y.2 _ _ e]

theorem inv (x : On i a g) : On i a⁻¹ g⁻¹ := by
  constructor
  · intro v
    have e := x.1 (g⁻¹ • v)
    rw [smul_inv_smul] at e
    conv_rhs => rw [e,mulVec_mulVec,←SpecialLinearGroup.coe_mul,inv_mul_cancel,
      SpecialLinearGroup.coe_one,one_mulVec]
  intro v j n
  have e := x.2 (g⁻¹ • v) _ n
  rw [smul_inv_smul] at e
  exact e.symm

theorem move_local (r l : J i) (e : r ≠ l) (c : K) :
    ∃ g, On (J := J) i (move K e c) g := by
  have n : (⟨i,r⟩ : Sigma J) ≠ ⟨i,l⟩ := by simpa using e
  refine ⟨move K n c,?_,?_⟩
  · intro x
    rw [elementary,Pi.add_apply,Pi.single_eq_same]
    change _ = transvection _ _ _ *ᵥ x i
    rw [transvection,add_mulVec,one_mulVec,single_mulVec]
    rfl
  intro x j m
  rw [elementary,Pi.add_apply,Pi.single_eq_of_ne m,add_zero]

end On

def localRange (i : I) : Subgroup (Local K J i) where
  carrier := {a | ∃ g, On i a g}
  one_mem' := ⟨_,On.one⟩
  inv_mem' := by rintro _ ⟨g,h⟩; exact ⟨_,h.inv⟩
  mul_mem' := by rintro _ _ ⟨g,h⟩ ⟨l,k⟩; exact ⟨_,h.mul k⟩

theorem liftable (i : I) (a : Local K J i) : ∃ g, On i a g := by
  have e : localRange (J := J) (K := K) i = ⊤ := generated On.move_local
  exact (show a ∈ localRange (J := J) (K := K) i by rw [e]; exact Subgroup.mem_top _)

def insertBlock (i : I) : Local K J i →* GroupOf K J where
  toFun a := (liftable i a).choose
  map_one' := (liftable i _).choose_spec.unique On.one
  map_mul' a b := (liftable i _).choose_spec.unique
    ((liftable i a).choose_spec.mul (liftable i b).choose_spec)

theorem inserted (i : I) (a : Local K J i) : On i a (insertBlock i a) :=
  (liftable i a).choose_spec

end QIso.BlockTest.Standard
