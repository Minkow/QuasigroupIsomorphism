import Quasigroup.DescentReply

/-! A call on the quotient followed by a single call on the invariant
subspace. Each generator of the first answer is reused on the second
call. An empty first answer bypasses that call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) {D : AddSubgroup M} (h : InvariantUnder G D)

include h in
theorem bySpace : P.Reduction (MonoidHom.id G) D := by
  refine ⟨Function.surjective_id,h,?_,?_⟩
  · intro x hx v
    have e : x = 1 := hx
    rw [e,one_smul,sub_self]
    exact D.zero_mem
  intro x hx
  have e : x = 1 := hx
  rw [e,P.identity]
  exact D.zero_mem

def subaction : DistribMulAction (P.through h) D where
  smul g x := ⟨g.val • x.val,h _ _ x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul a b x := Subtype.ext (mul_smul a.val b.val x.val)
  smul_zero g := Subtype.ext (smul_zero g.val)
  smul_add g x y := Subtype.ext (smul_add g.val x.val y.val)

def restricted : letI := P.subaction h; Patch (P.through h) D := by
  letI := P.subaction h
  exact fromFunction (fun g : P.through h => (⟨P.error g.val,g.property⟩ : D))
    (fun a b => Subtype.ext (P.cocycle a.val b.val))

theorem restriction (g : P.through h) : letI := P.subaction h
    ((P.restricted h).error g).val = P.error g.val := by
  letI := P.subaction h
  unfold restricted
  rw [fromFunction_value]

def subtarget (u : G) (w : M) (ok : P.error u - w ∈ D) : D :=
  ⟨P.reset u w,h u⁻¹ _ (by simpa only [neg_sub] using D.neg_mem ok)⟩

theorem reduce_target (u : G) (w : M) (ok : P.error u - w ∈ D) (g : G) :
    letI := P.subaction h
    P.error g = w ↔ ∃ x : P.through h, u*(P.through h).subtype x = g ∧
      (P.restricted h).error x = P.subtarget h u w ok := by
  letI := P.subaction h
  have iff (x : P.through h) :
      P.error (u*x.val) = w ↔ (P.restricted h).error x = P.subtarget h u w ok := by
    rw [Subtype.ext_iff,P.restriction,← sub_eq_zero,P.reset_identity,
      smul_eq_zero_iff_eq,sub_eq_zero]
    rfl
  constructor
  · intro t
    have a : u⁻¹*g ∈ P.through h := by
      rw [P.offset,t]
      simpa only [neg_sub] using D.neg_mem ok
    refine ⟨⟨_,a⟩,mul_inv_cancel_left u g,(iff _).mp ?_⟩
    simpa only [mul_inv_cancel_left] using t
  rintro ⟨x,rfl,hx⟩
  exact (iff x).mpr hx

abbrev OnSubspace := letI := P.subaction h
  ∀ (S : Set (P.through h)), Subgroup.closure S = ⊤ →
    ∀ v : D, (P.restricted h).Solution v

def splitOnce (w : M) (first : (P.bySpace h).Output w) (second : P.OnSubspace h) :
    P.Solution w := by
  refine (P.bySpace h).finish w first ?_
  intro u S success
  letI := P.subaction h
  have gen : Subgroup.closure S = P.through h :=
    Subgroup.ext (fun g => (P.bySpace h).source success g)
  have ok : P.error u - w ∈ D := (success u).mpr
    (mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩)
  let b := second _ (subtype_generates (P.through h) gen) (P.subtarget h u w ok)
  exact ⟨_,b.property.send (P.through h).subtype u (P.reduce_target h u w ok)⟩

end QIso.Gluing.Patch
