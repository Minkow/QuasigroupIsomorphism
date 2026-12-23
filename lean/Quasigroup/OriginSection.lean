import Quasigroup.PermutationOrigin

/-! Passing to an invariant section costs no new permutation
positions, including in modular characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Module Finset
universe u v w r s
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {G : Type w} [Group G] {X : Type r} {J : Type s}

namespace Origin
variable {q : G →* Equiv.Perm X} {ρ : G →* End k V} (P : Origin q ρ)
    (U : Submodule k V)

def sub := (U.comap P.take).map P.W.subtype

theorem le : P.sub U ≤ P.W := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

def lift : P.sub U →ₗ[k] U :=
  (P.take.comp (Submodule.inclusion (P.le U))).codRestrict U (by
    rintro ⟨_,x,hx,rfl⟩
    exact hx)

theorem lift_surj : Function.Surjective (P.lift U) := by
  intro y
  obtain ⟨x,hx⟩ := P.onto y.val
  have mem : x ∈ U.comap P.take := Submodule.mem_comap.mpr (hx ▸ y.property)
  exact ⟨⟨x.val,x,mem,rfl⟩,Subtype.ext hx⟩

theorem sub_stable (keep : ∀ g, ∀ y ∈ U, ρ g y ∈ U) (g : G) (x : X → k)
    (hx : x ∈ P.sub U) : permRep k q g x ∈ P.sub U := by
  obtain ⟨x,hx,rfl⟩ := hx
  exact ⟨_,Submodule.mem_comap.mpr (by rw [P.action]; exact keep _ _ hx :
    P.take ⟨permRep k q g x.val,P.stable _ _ x.property⟩ ∈ U),rfl⟩

variable {Y : Type s} [AddCommGroup Y] [Module k Y]

def subquotient (η : G →* End k Y) (keep : ∀ g, ∀ y ∈ U, ρ g y ∈ U)
    (f : U →ₗ[k] Y) (onto : Function.Surjective f)
    (eq : ∀ g y, f ⟨ρ g y.val,keep g y.val y.property⟩ = η g (f y)) :
    Origin q η where
  W := P.sub U
  stable := P.sub_stable U keep
  take := f.comp (P.lift U)
  onto := onto.comp (P.lift_surj U)
  action g x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← eq]
    apply congrArg f
    apply Subtype.ext
    exact P.action g (Submodule.inclusion (P.le U) x)

def toPart (R : Submodule k V) : U →ₗ[k] part U R :=
  (R.mkQ.comp U.subtype).codRestrict _ fun x => ⟨x.val,x.property,rfl⟩

def quotient (R : Submodule k V) (η : G →* End k (part U R))
    (keep : ∀ g, Preserves U R (ρ g)) (eq : ∀ g, η g = (keep g).down) :
    Origin q η := P.subquotient U η (fun g => (keep g).big) (toPart U R) (by
      intro y
      obtain ⟨x,hx,rfl⟩ := representative U R y
      exact ⟨⟨x,hx⟩,rfl⟩) (fun g _ => by rw [eq]; rfl)

end Origin
end QIso.Gluing
