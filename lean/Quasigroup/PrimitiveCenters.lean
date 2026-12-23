import Quasigroup.CenterCoverage

/-! A basis of the fixed space distinguishes every pair of simple
factors. The last survivors are exactly their central identities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open Module CommutativeScan
universe u v w t
variable (F : Type u) [Field F] [Finite F] {C : Type v} [CommRing C] [Algebra F C]

variable {I : Type w} {K : I → Type t} [∀ i, Field (K i)] (π : ∀ i, C →+* K i)

def Spots := ∀ i, ∃ e : C, π i e = 1 ∧ ∀ j, j ≠ i → π j e = 0

theorem distinguish (sep : Detects π) (all : Spots π) {i j : I}
    (e : label F (π i) = label F (π j)) : i = j := by
  by_contra ne
  obtain ⟨x,h,k⟩ := all i
  have fix : x ∈ fixed F C := by
    rw [mem,← sub_eq_zero]
    apply sep
    intro t
    rw [map_sub,map_pow]
    by_cases p : t = i
    · subst t
      rw [h,one_pow,sub_self]
    rw [k t p,zero_pow Nat.card_pos.ne',sub_self]
  let y : fixed F C := ⟨x,fix⟩
  have z : label F (π j) y = 0 := (base F (π j)).injective
    (((eval F (π j) y).symm.trans (k j (Ne.symm ne))).trans (map_zero _).symm)
  have t : π i y.val = 1 := h
  rw [eval,e,z,map_zero] at t
  exact zero_ne_one t

variable [Finite C]
def tests (F C : Type*) [Field F] [Finite F] [CommRing C] [Algebra F C] [Finite C] :=
  letI : FiniteDimensional F ↥(fixed F C) := Module.Finite.of_finite
  Finset.univ.toList.map (finBasis F ↥(fixed F C))

def survivors (F C : Type*) [Field F] [Finite F] [CommRing C] [Algebra F C] [Finite C] :=
  pieces F (tests F C)

theorem separate (sep : Detects π) (all : Spots π)
    {e : C} (he : e ∈ survivors F C) {i j : I} (a : π i e = 1) (b : π j e = 1) :
    i = j := by
  letI : FiniteDimensional F ↥(fixed F C) := Module.Finite.of_finite
  apply distinguish F π sep all
  apply (finBasis F ↥(fixed F C)).ext
  intro k
  exact agree F π i j he a b _ (List.mem_map.mpr ⟨k,by simp,rfl⟩)

def index (sep : Detects π) (all : Spots π) : ↥(survivors F C) ≃ I := by
  refine ⟨fun e => (found F π sep e.property).choose,
    fun i => ⟨(covered F π (tests F C) i).choose,(covered F π (tests F C) i).choose_spec.1⟩,?_,?_⟩
  · intro e
    have t := (covered F π (tests F C) (found F π sep e.property).choose).choose_spec
    exact Subtype.ext (unique F π _ t.1 e.property t.2 (found F π sep e.property).choose_spec)
  intro i
  have h := (covered F π (tests F C) i).choose_spec
  exact separate F π sep all h.1 (found F π sep h.1).choose_spec h.2

theorem hit (sep : Detects π) (all : Spots π) (e : ↥(survivors F C)) :
    π (index F π sep all e) e.val = 1 := (found F π sep e.property).choose_spec

theorem misses (sep : Detects π) (all : Spots π) (e : ↥(survivors F C))
    {j : I} (ne : j ≠ index F π sep all e) : π j e.val = 0 :=
  Classical.byContradiction fun h => ne
    (separate F π sep all e.property (binary F π e.property j h) (hit F π sep all e))

end QIso.CentralSplit
