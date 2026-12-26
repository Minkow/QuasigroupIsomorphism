import Supplement.LinearModel.Point

/-!
# All scalar choices on the split torus

Three coordinates serve as the determinant partner and the two
interchange partners. On all remaining pairs, failure of the root
identity would allow independent choices from Kˣ in two copies of a
commutative operator ring of cardinality at most that of V. The
single-coordinate labels use the same two copies. In small fields
we use a second estimate with just one bit per pair and one copy.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}
open Finset Toric
attribute [local instance] finiteOps
variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p] [CharP K p]
include p

theorem split_data (m : MovingPairs R) (room : 7 ≤ Fintype.card N) (hq : 3 ≤ Nat.card K) :
    (Nat.card K-1) ^ ((Fintype.card N-3).choose 2 + (Fintype.card N-3)) ≤ Nat.card V ^ 2 ∧
    2 ^ ((Fintype.card N-3).choose 2) ≤ Nat.card V := by
  have h : 5 ≤ Fintype.card N := by omega
  let S : Set (Ops V) := {x | ∃ (i j : N) (ij : i ≠ j) (a : Kˣ), x = R (diag h ij a)}
  let A := (Subring.closure S).toAddSubgroup
  have bound : Nat.card A ≤ Nat.card V := by
    refine Commuting.bound S p ?_ (Nat.sub_pos_of_lt Finite.one_lt_card) (coprime K p) ?_
    · rintro _ ⟨i,j,ij,a,rfl⟩ _ ⟨k,l,kl,b,rfl⟩
      exact (commute_diag h ij kl a b).map R
    rintro _ ⟨i,j,ij,a,rfl⟩
    rw [←map_pow,per_diag,map_one]
  haveI : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,l,jl⟩ := exists_pair_ne N
  obtain ⟨r,rj,rl,_,_⟩ := Coefficient.pick4 h j l j l
  let I := (univ : Finset N) \ {j,l,r}
  have free (i : I) : i.val ≠ j ∧ i.val ≠ l ∧ i.val ≠ r := by
    have a : i.val ∉ ({j,l,r} : Finset N) := (mem_sdiff.mp i.property).2
    simpa only [mem_insert,mem_singleton,not_or] using a
  have card : Fintype.card I = Fintype.card N - 3 := by
    unfold I
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,
      card_eq_three.mpr ⟨j,l,r,jl,rj.symm,rl.symm,rfl⟩]
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have ng : g ≠ 1 := by
    haveI : Nontrivial Kˣ :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_units]; omega)
    obtain ⟨a,na⟩ := exists_ne (1 : Kˣ)
    obtain ⟨t,e⟩ := (Submonoid.mem_powers_iff _ _).mp (gen a)
    intro bad
    rw [bad,one_pow] at e
    exact na e.symm
  let f (i k : I) := term h R (free i).2.2 (free k).2.2 g
  have mem (i k : I) (a : Kˣ) : f i k a ∈ A.prod A := by
    have t (s : Kˣ) : R (diag h (free i).2.2 s * diag h (free k).2.2 g) ∈ A := by
      rw [map_mul]
      exact (Subring.closure S).mul_mem
        (Subring.subset_closure ⟨_,_,_,s,rfl⟩) (Subring.subset_closure ⟨_,_,_,g,rfl⟩)
    exact ⟨t a,t (g*a)⟩
  let v (i : I) := singleTerm h R (free i).2.2 g
  have one (i : I) (a : Kˣ) : v i a ∈ A.prod A :=
    ⟨Subring.subset_closure ⟨_,_,_,a,rfl⟩,Subring.subset_closure ⟨_,_,_,g*a,rfl⟩⟩
  have b : Nat.card Kˣ ^ ((Fintype.card I).choose 2 + Fintype.card I) ≤ Nat.card (A.prod A) := by
    rw [pow_add]
    apply labels (A.prod A) f v mem one
    · intro i
      haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨k,ki⟩ := exists_ne i
      obtain ⟨ij,il,ir⟩ := free i
      obtain ⟨kj,kl,kr⟩ := free k
      have n : i.val ≠ k.val := mt Subtype.ext ki.symm
      refine ⟨singleRead h R ij,single_inj h p room m ij kl n il kj.symm jl
        ir rj.symm kr rl.symm gen ng,?_⟩
      intro u ui a
      exact single_off h R ij ir rj.symm (free u).2.2 (mt Subtype.ext ui) (free u).1 g a
    intro i k ik
    obtain ⟨ij,il,ir⟩ := free i
    obtain ⟨kj,kl,kr⟩ := free k
    have n : i.val ≠ k.val := mt Subtype.ext ik
    refine ⟨read h R ij kl,read_inj h p room m ij kl n il kj.symm jl
      ir rj.symm kr rl.symm gen ng,?_,?_⟩
    · intro u v a d
      exact read_off h R ij kl n il kj.symm jl ir rj.symm kr rl.symm (free u).2.2 (free v).2.2
        (free u).1 (free v).1 (free u).2.1 (free v).2.1
        (d.imp (fun z => ⟨mt Subtype.ext z.1,mt Subtype.ext z.2⟩)
          (fun z => ⟨mt Subtype.ext z.1,mt Subtype.ext z.2⟩)) g a
    intro u a
    exact read_single h R ij kl n il kj.symm jl ir rj.symm kr rl.symm (free u).2.2 (free u).1
      (free u).2.1 g a
  rw [Nat.card_units,card,Nat.card_congr (A.prodEquiv A).toEquiv,Nat.card_prod,←sq] at b
  refine ⟨b.trans (Nat.pow_le_pow_left bound 2),?_⟩
  let w (i k : I) := bit (f i k g).1
  have u : Nat.card Bool ^ (Fintype.card I).choose 2 ≤ Nat.card A := by
    apply pairs A w (fun i k a => bit_mem (A := A) (mem i k g).1 a)
    intro i k ik
    obtain ⟨ij,il,ir⟩ := free i
    obtain ⟨kj,kl,kr⟩ := free k
    have n : i.val ≠ k.val := mt Subtype.ext ik
    let P := pairCut R (turn h K ij) (turn h K kl)
    have nz : P (f i k g).1 ≠ 0 := by
      have e := congrArg Prod.fst (read_term h R ij kl n il kj.symm jl ir rj.symm kr rl.symm g g)
      exact ne_of_eq_of_ne e (nonzero_pair h room m ij kl n il ir rj.symm kr rl.symm ng ng)
    refine ⟨P,?_,?_⟩
    · intro a b e
      simp only [w,map_bit] at e
      exact bit_inj nz e
    intro u v a d
    have z : P (f u v g).1 = 0 := congrArg Prod.fst
      (read_off h R ij kl n il kj.symm jl ir rj.symm kr rl.symm (free u).2.2 (free v).2.2
        (free u).1 (free v).1 (free u).2.1 (free v).2.1
        (d.imp (fun y => ⟨mt Subtype.ext y.1,mt Subtype.ext y.2⟩)
          (fun y => ⟨mt Subtype.ext y.1,mt Subtype.ext y.2⟩)) g g)
    unfold w
    rw [map_bit,z,zero_bit]
  rw [Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,card] at u
  exact u.trans bound

theorem split_bound (m : MovingPairs R) (room : 7 ≤ Fintype.card N) (hq : 3 ≤ Nat.card K) :
    (Nat.card K-1) ^ ((Fintype.card N-3).choose 2) ≤ Nat.card V ^ 2 :=
  (Nat.pow_le_pow_right (by omega : 0 < Nat.card K-1) (Nat.le_add_right _ _)).trans
    (split_data p m room hq).1

end QIso.Supplement.LinearModel
