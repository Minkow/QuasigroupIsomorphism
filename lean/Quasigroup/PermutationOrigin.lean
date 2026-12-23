import Quasigroup.Residual

/-! A section of an explicit permutation module. A presentation by
a spanning orbit family also covers nonfaithful actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Module Finset
universe u v w r s
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {G : Type w} [Group G] {X : Type r} {J : Type s}

def permute (k : Type u) [Field k] (e : Equiv.Perm X) : End k (X → k) where
  toFun f := f ∘ e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_single (e : Equiv.Perm X) (x : X) (c : k) :
    permute k e (Pi.single x c) = Pi.single (e x) c := by
  funext y
  change (Pi.single x c : X → k) (e.symm y) = _
  by_cases h : y = e x
  · subst y
    rw [Equiv.symm_apply_apply,Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (show e.symm y ≠ x from fun q => h (e.symm_apply_eq.mp q)),
    Pi.single_eq_of_ne h]

def permRep (k : Type u) [Field k] (q : G →* Equiv.Perm X) : G →* End k (X → k) where
  toFun g := permute k (q g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

structure Origin (q : G →* Equiv.Perm X) (ρ : G →* End k V) where
  W : Submodule k (X → k)
  stable : ∀ g, ∀ x ∈ W, permRep k q g x ∈ W
  take : W →ₗ[k] V
  onto : Function.Surjective take
  action : ∀ g x, take ⟨permRep k q g x.val,stable g x.val x.property⟩ = ρ g (take x)

variable [Fintype X] (v : X → V)

def combine (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    (f : X → V) : (X → k) →ₗ[k] V :=
  ∑ i, (LinearMap.proj (R := k) (φ := fun _ : X => k) i).smulRight (f i)

theorem combine_apply (x : X → k) : combine k V v x = ∑ i, x i • v i := by
  rw [combine,LinearMap.sum_apply]
  rfl

theorem combine_single (i : X) (c : k) : combine k V v (Pi.single i c) = c • v i := by
  rw [combine_apply,Fintype.sum_eq_single i]
  · rw [Pi.single_eq_same]
  intro j hj
  rw [Pi.single_eq_of_ne hj,zero_smul]

theorem combine_on (e : Equiv.Perm X) (f : End k V) (equiv : ∀ i, v (e i) = f (v i))
    (x : X → k) : combine k V v (permute k e x) = f (combine k V v x) := by
  conv_lhs => rhs; rhs; rw [← sum_singles x]
  rw [map_sum,map_sum,combine_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [permute_single,combine_single,equiv,map_smul]

theorem combine_surj (k : Type u) [Field k] [Module k V] (span : Submodule.span k (Set.range v) = ⊤) :
    Function.Surjective (combine k V v) := by
  rw [← LinearMap.range_eq_top,← top_le_iff,← span,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  exact ⟨Pi.single x 1,by rw [combine_single,one_smul]⟩

def presentation (q : G →* Equiv.Perm X) (ρ : G →* End k V)
    (span : Submodule.span k (Set.range v) = ⊤)
    (equiv : ∀ g i, v (q g i) = ρ g (v i)) : Origin q ρ where
  W := ⊤
  stable := fun _ _ _ => trivial
  take := (combine k V v).comp (Submodule.subtype ⊤)
  onto := by
    intro y
    obtain ⟨x,hx⟩ := combine_surj v k span y
    exact ⟨⟨x,trivial⟩,hx⟩
  action := fun g x => combine_on v (q g) (ρ g) (equiv g) x.val

end QIso.Gluing
