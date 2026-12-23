import Quasigroup.SupportedBlocks

/-! The sum-zero representation and its quotients by constants.
The model permits a zero kernel, including in the modular case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]

def total (p : ℕ) [Fact p.Prime] (I : Type w) [Fintype I] : (I → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun x := ∑ i, x i
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by
    change ∑ i, c • f i = c • ∑ i, f i
    rw [Finset.smul_sum]

abbrev Space (p : ℕ) [Fact p.Prime] (I : Type w) [Fintype I] := LinearMap.ker (total p I)

theorem dimension (p : ℕ) [Fact p.Prime] [Nonempty I] :
    finrank (ZMod p) (Space p I) + 1 = Fintype.card I := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h : Function.Surjective (total p I) := by
    intro x
    exact ⟨Pi.single i x,(Finset.sum_pi_single' i x _).trans (if_pos (Finset.mem_univ i))⟩
  have d := (total p I).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_self,finrank_pi,add_comm] at d
  exact d

abbrev part (p : ℕ) [Fact p.Prime] (A : Finset I) :=
  LinearMap.ker ((total p I).domRestrict (support (ZMod p) (ZMod p) A))

def incl (p : ℕ) [Fact p.Prime] (A : Finset I) : part p A →ₗ[ZMod p] Space p I where
  toFun x := ⟨x.val.val,x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_part (p : ℕ) [Fact p.Prime] (A : Finset I) (pos : A.Nonempty) :
    finrank (ZMod p) (part p A) + 1 = A.card := by
  obtain ⟨i,hi⟩ := pos
  let f := (total p I).domRestrict (support (ZMod p) (ZMod p) A)
  have surj : Function.Surjective f := by
    intro c
    refine ⟨⟨Pi.single i c,?_⟩,(Finset.sum_pi_single' i c _).trans (if_pos (Finset.mem_univ i))⟩
    intro j hj
    exact Pi.single_eq_of_ne (fun e : j = i => hj (e.symm ▸ hi)) _
  have t := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,support_rank,finrank_self,
    mul_one,add_comm] at t
  exact t

structure Model (H : Subgroup G) (Q : Space p I →ₗ[ZMod p] V) : Prop where
  onto : Function.Surjective Q
  constant : ∀ x, Q x = 0 → ∀ i j, x.val i = x.val j
  permutes : ∀ g ∈ H, ∃ σ : Equiv.Perm I, ∀ x : Space p I,
    ∃ y : Space p I, (∀ i, y.val (σ i) = x.val i) ∧ Q y = g • Q x

variable {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} (m : Model H Q)
include m

theorem equal {x y : Space p I} (h : Q x = Q y) (i j : I) :
    x.val i - y.val i = x.val j - y.val j :=
  m.constant (x-y) (by rw [map_sub,h,sub_self]) i j

theorem rank_kernel [Nonempty I] : finrank (ZMod p) (LinearMap.ker Q) ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let f : LinearMap.ker Q →ₗ[ZMod p] ZMod p :=
    (LinearMap.proj i).comp ((Space p I).subtype.comp (LinearMap.ker Q).subtype)
  have inj : Function.Injective f := by
    intro x y t
    apply Subtype.ext
    apply Subtype.ext
    funext j
    have e : Q x.val = Q y.val :=
      (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
    exact sub_eq_zero.mp ((equal m e j i).trans (sub_eq_zero.mpr t))
  simpa only [finrank_self] using LinearMap.finrank_le_finrank_of_injective inj

theorem ambient [Nonempty I] :
    Fintype.card I ≤ finrank (ZMod p) V + 2 ∧ finrank (ZMod p) V + 1 ≤ Fintype.card I := by
  have eq := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr m.onto,finrank_top] at eq
  have e := dimension (I := I) p
  have t := rank_kernel m
  omega

theorem inject {A : Finset I} (out : ∃ i, i ∉ A) :
    Function.Injective (Q.comp (incl p A)) := by
  obtain ⟨i,hi⟩ := out
  intro x y t
  have e := equal m (x := incl p A x) (y := incl p A y) t
  apply Subtype.ext
  apply Subtype.ext
  funext j
  apply sub_eq_zero.mp
  refine (e j i).trans ?_
  change x.val.val i - y.val.val i = 0
  rw [x.val.property i hi,y.val.property i hi,sub_self]

theorem rank_image {A : Finset I} (pos : A.Nonempty) (out : ∃ i, i ∉ A) :
    finrank (ZMod p) (LinearMap.range (Q.comp (incl p A))) + 1 = A.card := by
  rw [LinearMap.finrank_range_of_inj (inject m out)]
  exact rank_part p A pos

end QIso.CyclicScan.Deleted
