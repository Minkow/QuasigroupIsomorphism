import Quasigroup.CyclicFieldDecode

/-! Recover the field size and the dimension over it by counting the accepted keys. The reference realization is only used in the proof. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable {K : Type w} [Field K] {Y : Type v} [AddCommGroup Y] [Module K Y]

namespace Chart
variable (B : Chart G X Y K) (a : X) (U : List X) (full : ∀ z, z ∈ U)
    (gen : groupOf S = ⊤) (cyc : Spans G a)

include B full gen cyc

theorem count (nz : a ≠ 0) (once : U.Nodup) :
    (records S a U).length = Nat.card K := by
  let L := scalars S a U
  let T := L.toFinset
  have nod : L.Nodup := by rw [show L = _ from order_eq S a]; exact once.filter _
  have k (b : X) : b ∈ T ↔ ∃ c : K, B.key a c = b :=
    List.mem_toFinset.trans (B.range S a U full gen cyc)
  let f : K → ↥T := fun c => ⟨B.key a c,(k _).mpr ⟨c,rfl⟩⟩
  have i : Function.Injective f := fun _ _ e => B.injective a nz (congrArg Subtype.val e)
  have b : Function.Surjective f := by
    intro y
    obtain ⟨c,h⟩ := (k y.val).mp y.property
    exact ⟨c,Subtype.ext h⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨i,b⟩),Nat.card_eq_fintype_card,
    Fintype.card_coe,List.toFinset_card_of_nodup nod]
  exact (List.length_map Row.key).symm

theorem rank (nz : a ≠ 0) (once : U.Nodup) :
    Nat.log (records S a U).length U.length = finrank K Y := by
  letI : Finite K := Finite.of_injective _ (B.injective a nz)
  letI : Finite Y := Finite.of_surjective _ B.e.surjective
  letI : Module.Finite K Y := Module.Finite.of_finite
  have e : U.toFinset = Finset.univ := by ext x; simp [full]
  have j : U.length = Nat.card Y := by
    rw [←List.toFinset_card_of_nodup once,e,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact Nat.card_congr B.e.toEquiv
  rw [B.count S a U full gen cyc nz once,j,
    (show Nat.card Y = Nat.card K ^ finrank K Y from Module.natCard_eq_pow_finrank (K := K)),
    Nat.log_pow Finite.one_lt_card]

end Chart
end QIso.CyclicField

