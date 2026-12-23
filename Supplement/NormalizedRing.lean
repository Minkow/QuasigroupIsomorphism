import Supplement.SimpleRingCriterion
import Quasigroup.CliffordMarginal

/-!
# A maximal normalized scalar field

Choose a maximal commutative ring of additive endomorphisms normalized
by the group. Primitivity and irreducibility prove that it is a field.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module Clifford
universe v
variable {V : Type v} [AddCommGroup V] {P : Subgroup (AddAut V)}

abbrev Ops (V : Type v) [AddCommGroup V] := AddMonoid.End V

def transport (g : AddAut V) : Ops V ≃+* Ops V where
  toFun f := g.toAddMonoidHom.comp (f.comp g.symm.toAddMonoidHom)
  invFun f := g.symm.toAddMonoidHom.comp (f.comp g.toAddMonoidHom)
  left_inv f := AddMonoidHom.ext (fun x => by simp)
  right_inv f := AddMonoidHom.ext (fun x => by simp)
  map_add' f h := AddMonoidHom.ext (fun x => map_add g (f (g.symm x)) (h (g.symm x)))
  map_mul' f h := AddMonoidHom.ext (fun x => by
    change g (f (h (g.symm x))) = g (f (g.symm (g (h (g.symm x)))))
    rw [g.symm_apply_apply])

theorem transport_apply (g : AddAut V) (a : Ops V) (x : V) :
    transport g a (g x) = g (a x) := by
  change g (a (g.symm (g x))) = _
  rw [g.symm_apply_apply]

theorem transport_mul (g h : AddAut V) (a : Ops V) :
    transport (g*h) a = transport g (transport h a) := rfl

theorem transport_inv (g : AddAut V) (a : Ops V) :
    transport g (transport g⁻¹ a) = a :=
  (transport g).apply_symm_apply a

def Normalized (P : Subgroup (AddAut V)) (A : Subring (Ops V)) :=
  ∀ g : P, ∀ a ∈ A, transport g.val a ∈ A

def Commutative (A : Subring (Ops V)) := ∀ a ∈ A, ∀ b ∈ A, a*b = b*a

structure MaximalScalars (P : Subgroup (AddAut V)) (A : Subring (Ops V)) : Prop where
  norm : Normalized P A
  comm : Commutative A
  maximal : ∀ B, Normalized P B → Commutative B → A ≤ B → B ≤ A

scoped instance finiteOps [Finite V] : Finite (Ops V) :=
  Finite.of_injective (fun a : Ops V => fun x => a x)
    (fun _ _ e => AddMonoidHom.ext (congrFun e))

scoped instance finiteLinear [Finite V] {K : Type v} [Field K] [Module K V] : Finite (End K V) :=
  Finite.of_injective (fun a : End K V => fun x => a x)
    (fun _ _ e => LinearMap.ext (congrFun e))

theorem maximal_ring (P : Subgroup (AddAut V)) [Finite V] :
    ∃ A : Subring (Ops V), MaximalScalars P A := by
  letI : Finite (Subring (Ops V)) := Finite.of_injective
    (fun A : Subring (Ops V) => (A : Set (Ops V))) SetLike.coe_injective
  let S := {A : Subring (Ops V) | Normalized P A ∧ Commutative A}
  have h : S.Nonempty := by
    refine ⟨⊥,?_,?_⟩
    · intro g a ha
      obtain ⟨n,rfl⟩ := Subring.mem_bot.mp ha
      rw [map_intCast]
      exact Subring.mem_bot.mpr ⟨n,rfl⟩
    intro a ha b hb
    obtain ⟨n,rfl⟩ := Subring.mem_bot.mp ha
    exact (Int.cast_commute n b).eq
  obtain ⟨A,a,b⟩ := S.toFinite.exists_maximal h
  exact ⟨A,a.1,a.2,fun _ m n => b ⟨m,n⟩⟩

variable {A : Subring (Ops V)}

def Normalized.movement (h : Normalized P A) : Motion P A V where
  act := P.subtype
  moves g a := ⟨⟨_,h g _ a.property⟩,fun x => (transport_apply g.val a.val x).symm⟩

theorem Normalized.simple [Finite V] [Nontrivial V] (h : Normalized P A)
    (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive) :
    Simple A :=
  simple_of_motion h.movement irr prim
    (fun _ z => Subtype.ext (AddMonoidHom.ext z))

def MaximalScalars.field [Finite V] [Nontrivial V] (h : MaximalScalars P A)
    (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive) :
    Field A := by
  letI : Nontrivial A := by
    obtain ⟨x,n⟩ := exists_ne (0 : V)
    exact ⟨1,0,fun e => n (DFunLike.congr_fun (congrArg Subtype.val e) x)⟩
  exact (h.norm.simple irr prim).commutingField
    (fun a b => Subtype.ext (h.comm a.val a.property b.val b.property))

end QIso.Supplement.Matrix
