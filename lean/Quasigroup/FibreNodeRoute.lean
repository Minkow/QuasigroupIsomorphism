import Quasigroup.FibreNodePermutation
import Quasigroup.FibreNodePair

/-! Two marked elements detect the entire freedom at one position over a prescribed base. The same pair search is used on both sides, with arbitrary enumeration orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

variable [∀ i, Fintype (T i)] (two : Factors.PairGeneration.{u})
def mark (T : I → Type u) [∀ i, Group (T i)] [∀ i, Fintype (T i)] (i : I) :
    Label T := ⟨i,pin (T i)⟩

include two in
theorem fixes (i : I) (x : ∀ i, T i) :
    action D na (D.shift x) (mark T i) = mark T i ↔ x i = 1 := by
  rw [mark,shifted]
  constructor
  · intro h
    have e := sigma_mk_injective h
    exact (pair_iff _).mp (pair two (na i)) (x i) (congrArg Prod.fst e) (congrArg Prod.snd e)
  intro h
  rw [h,map_one,MulAut.one_apply,MulAut.one_apply]

include two in
theorem detects (i : I) (a b : H) :
    D.same i a b ↔ π a = π b ∧ action D na a (mark T i) = action D na b (mark T i) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    rw [map_mul,map_mul,D.projected,mul_one,Perm.mul_apply,(fixes na two i x).mpr hx]
    exact ⟨rfl,rfl⟩
  rintro ⟨p,q⟩
  obtain ⟨x,rfl⟩ := (D.adjust a b).mp p
  rw [map_mul,Perm.mul_apply] at q
  exact ⟨x,rfl,(fixes na two i x).mp ((action D na a).injective q.symm)⟩

def route (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i))
    (two : Factors.PairGeneration.{u}) : Route D na (Label T) where
  move := action D na
  root := mark T
  same := detects na two
  owner := Sigma.fst
  land _ _ := rfl

end QIso.FibreNode

