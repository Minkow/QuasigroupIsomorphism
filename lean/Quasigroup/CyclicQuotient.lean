import Quasigroup.CyclicExact

/-! A second projection test recognizes exactly the equivariant quotients. At most one seed per target point is needed. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (S : List G) (x : X) (y : Y)

variable (all : groupOf S = ⊤) (gen : Spans G x) (ok : single S x y = true)

def ontoTest : Bool :=
  single S x y && decide ((pairs S x y).image Prod.snd = Finset.univ)

def answer (yes : ontoTest S x y = true) :=
  hom S x y all gen (show single S x y = true ∧ _ by simpa only [ontoTest,Bool.and_eq_true] using yes).1

include all gen in
theorem onto (yes : ontoTest S x y = true) :
    Function.Surjective (answer S x y all gen yes) := by
  have u := yes
  rw [ontoTest,Bool.and_eq_true] at u
  obtain ⟨ok,h⟩ := u
  have t := of_decide_eq_true h
  intro b
  have m : b ∈ (pairs S x y).image Prod.snd := by rw [t]; exact Finset.mem_univ _
  obtain ⟨⟨z,l⟩,mem,rfl⟩ := Finset.mem_image.mp m
  exact ⟨z,lookup S x y all gen ok mem⟩

include all gen in
theorem onto_iff : ontoTest S x y = true ↔
    ∃ f : X →+ Y, f x = y ∧ (∀ (g : G) a, f (g • a) = g • f a) ∧ Function.Surjective f := by
  constructor
  · intro yes
    have h := (show single S x y = true ∧ _ by simpa only [ontoTest,Bool.and_eq_true] using yes).1
    exact ⟨_,start S x y all gen h,equivariant S x y all gen h,onto S x y all gen yes⟩
  rintro ⟨f,rfl,t,s⟩
  rw [ontoTest,Bool.and_eq_true]
  refine ⟨accepted S x f t,decide_eq_true (Finset.eq_univ_of_forall (fun b => ?_))⟩
  obtain ⟨a,rfl⟩ := s b
  have h := entry S x _ all gen (accepted S x f t) a
  refine Finset.mem_image.mpr ⟨_,h,?_⟩
  exact DFunLike.congr_fun (recovers S x all gen f t) a

variable (L : List Y)

def seek : Option Y := L.find? (ontoTest S x)

include all gen in
theorem seek_iff (covers : ∀ y, y ∈ L) : (seek S x L).isSome = true ↔
    ∃ f : X →+ Y, (∀ (g : G) a, f (g • a) = g • f a) ∧ Function.Surjective f := by
  rw [seek,List.find?_isSome]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨f,_,a⟩ := (onto_iff S x b all gen).mp h
    exact ⟨f,a⟩
  rintro ⟨f,a⟩
  exact ⟨f x,covers _,(onto_iff S x _ all gen).mpr ⟨f,rfl,a⟩⟩

end QIso.CyclicScan
