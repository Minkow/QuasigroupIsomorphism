import Quasigroup.MedianGreatest

/-! An additive change of coordinates and a reindexing transport the greatest minimizer, including all ties. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Median
open Finset
universe u v w t s i j
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
  {I : Type w} {J : Type i}
  (a : G ≃+ H) (e : I ≃ J) {F : Finset I} {B : Finset J}
  {S : I → AddSubgroup G} {T : J → AddSubgroup H}

def transport (U : AddSubgroup G) := U.map a.toAddMonoidHom

theorem back (U : AddSubgroup G) : transport a.symm (transport a U) = U := by
  ext x
  rw [transport,AddSubgroup.mem_map_equiv,transport,AddSubgroup.mem_map_equiv,
    AddEquiv.symm_symm,AddEquiv.symm_apply_apply]

theorem size (U : AddSubgroup G) : Nat.card (transport a U) = Nat.card U :=
  (Nat.card_congr (a.addSubgroupMap U).toEquiv).symm

theorem isometry (U V : AddSubgroup G) :
    gap (transport a U) (transport a V) = gap U V := by
  have c (P Q : AddSubgroup G) : ratio (transport a P) (transport a Q) = ratio P Q := by
    have h : transport a P ⊓ transport a Q = transport a (P ⊓ Q) :=
      (AddSubgroup.map_inf P Q _ a.injective).symm
    rw [ratio,h,size,size,ratio]
  rw [gap,c,c,gap]

variable (family : ∀ i, i ∈ F ↔ e i ∈ B)
  (graphs : ∀ i ∈ F, transport a (S i) = T (e i))
include family graphs

theorem same_score (U : AddSubgroup G) :
    score F S U = score B T (transport a U) := by
  apply prod_equiv e family
  intro i hi
  rw [← graphs i hi,isometry]

theorem best_iff (U : AddSubgroup G) :
    Best F S U ↔ Best B T (transport a U) := by
  constructor
  · intro b V
    have r := b (transport a.symm V)
    rw [same_score a e family graphs,same_score a e family graphs,
      show transport a (transport a.symm V) = V from back a.symm V] at r
    exact r
  intro b V
  rw [same_score a e family graphs,same_score a e family graphs]
  exact b _

theorem natural [Finite G] [Finite H] :
    transport a (center F S) = center B T := by
  apply unique _ (canonical B T)
  refine ⟨(best_iff a e family graphs _).mp (canonical F S).1,fun V h => ?_⟩
  have y := (best_iff a e family graphs (transport a.symm V)).mpr
    (by rwa [show transport a (transport a.symm V) = V from back a.symm V])
  have w : transport a (transport a.symm V) ≤ transport a (center F S) :=
    AddSubgroup.map_mono ((canonical F S).2 _ y)
  rwa [show transport a (transport a.symm V) = V from back a.symm V] at w

end QIso.Median

