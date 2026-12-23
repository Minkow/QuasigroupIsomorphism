import Quasigroup.TranslationRow
import Quasigroup.CyclicDual

/-! The number of retained homomorphisms on each orbit is the
size of that orbit. All homomorphisms are retained here, except
those nontrivial on the point stabilizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

namespace Row
variable (i : Row A X R)

theorem hom_finite (A : Type v) [AddCommGroup A] [Finite A]
    (R : Type r) [AddCommGroup R] [Finite R] : Finite (A →+ R) :=
  Finite.of_injective (fun f : A →+ R => (f : A → R)) DFunLike.coe_injective

instance [Finite A] [Finite X] [Finite R] : Finite (Row A X R) := by
  letI := hom_finite A R
  exact Finite.of_injective (fun j : Row A X R => (j.pos,j.L))
    (fun _ _ e => ext (congrArg Prod.fst e) (DFunLike.congr_fun (congrArg Prod.snd e)))

variable (p : Names A X)

abbrev Stab := AddAction.stabilizer A (origin p)

def orbit_equiv : {x : X // name A x = p} ≃ (A ⧸ Stab p) :=
  (Equiv.subtypeEquivRight fun x => (name_fiber p x).trans
    AddAction.mem_orbit_iff.symm).trans (AddAction.orbitEquivQuotientStabilizer A (origin p))

def factors (R : Type r) [AddCommGroup R] :
    {i : Row A X R // i.pos = p} ≃ ((A ⧸ Stab p) →+ R) where
  toFun i := QuotientAddGroup.lift _ i.val.L ((congrArg Stab i.property).ge.trans i.val.ok)
  invFun f := ⟨⟨p,f.comp (QuotientAddGroup.mk' _),by
    intro a m
    rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply]
    have e : QuotientAddGroup.mk' (Stab p) a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr m
    rw [e,map_zero]⟩,rfl⟩
  left_inv i := Subtype.ext (ext i.property.symm (fun _ => rfl))
  right_inv f := AddMonoidHom.ext fun x => by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Stab p) x
    rfl

variable [Finite A] [Finite X] [NeZero n] [Module (ZMod n) A]

omit [Finite X] in
theorem local_count :
    Nat.card {i : Row A X (ZMod n) // i.pos = p} = Nat.card {x : X // name A x = p} := by
  letI : Module (ZMod n) (A ⧸ Stab p) := AddCommGroup.zmodModule (n := n) (fun x => by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Stab p) x
    rw [←map_nsmul,ZModModule.char_nsmul_eq_zero n,map_zero])
  letI := hom_finite (A ⧸ Stab p) (ZMod n)
  letI := Fintype.ofFinite (A ⧸ Stab p)
  letI := Fintype.ofFinite ((A ⧸ Stab p) →+ ZMod n)
  rw [Nat.card_congr (factors p _),Nat.card_congr (orbit_equiv p),Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,row_count]

theorem total : Nat.card (Row A X (ZMod n)) = Nat.card X := by
  letI := Fintype.ofFinite (Names A X)
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (Row.pos (A := A) (R := ZMod n) (X := X))),
    ←Nat.card_congr (Equiv.sigmaFiberEquiv (name A (X := X))),Nat.card_sigma,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun p _ => local_count p)

end Row
end QIso.Shifts
