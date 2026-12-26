import Supplement.Recognition.OrbitBound
import Supplement.Recognition.Fourth
import Supplement.Recognition.PolarLocal

/-!
# Strict index bounds for higher-dimensional singular subspaces

Pairs handle dimensions two and three. For larger spaces, fix a
singular triple and vary the fourth vector. The additional target
outside the affine chart makes the bound strict even in dimension twelve.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] (hi : 11 ≤ finrank K V) {O : Model K V}
  {U : Submodule K V} {A : Subgroup (Derived O)} {x y z : V}

omit [Finite K] [Finite V] in
theorem Totally.extends {L : Submodule K V} (t : Totally O U) (l : L ≤ U)
    (m : z ∈ U) (n : z ∉ L) : Extends O L z :=
  ⟨n,t.singular m,fun _ k => t.1 z m _ (l k)⟩

include hi

theorem pair_count (s : Preserves A U) (d : finrank K U ≤ 3)
    (m : x ∈ U) (n : x ≠ 0) (a : Singular O x) (r : y ∈ U) (b : Extends O (K ∙ x) y) :
    Nat.card (PolarPoint O) < A.index := by
  letI : Nonempty (PolarPoint O) := ⟨Point.ofVec K n a⟩
  let I := Fin (Nat.card K ^ (finrank K V - 3))
  choose f hf using fun X : PolarPoint O =>
    many_extensions O hi (K ∙ X.vec) 1 (size_line K X.vec) (by decide)
  have reach (i : PolarPoint O × I) :
      ∃ g : Derived O, g.val x = i.1.vec ∧ g.val y = f i.1 i.2 := by
    have h := hf i.1 i.2
    obtain ⟨u,p,q⟩ := sing_two hi n i.1.nz a i.1.good b.out h.out b.good h.good
      ((h.orth _ (mem_span_singleton_self _)).trans (b.orth _ (mem_span_singleton_self _)).symm)
    obtain ⟨g,v,w,_⟩ := mimic O hi u x y 0
    exact ⟨g,v.trans p,w.trans q⟩
  choose g gx gy using reach
  have bound := orbit_bound s g ![x,y] (by
    intro j
    fin_cases j
    · exact m
    exact r) (by
    rintro ⟨X,i⟩ ⟨Y,j⟩ e
    have u := (gx _).symm.trans ((e 0).trans (gx _))
    have v := (gy _).symm.trans ((e 1).trans (gy _))
    have k : X = Y := Point.vec_injective u
    subst Y
    exact Prod.ext rfl ((f X).injective v))
  rw [Nat.card_prod,Nat.card_fin] at bound
  exact too_many Nat.card_pos (by omega) bound

theorem four_count {w : V} (s : Preserves A U) (d : 2 * finrank K U ≤ finrank K V)
    (m : x ∈ U) (n : x ≠ 0) (a : Singular O x) (r : y ∈ U) (b : Extends O (K ∙ x) y)
    (q : z ∈ U) (c : Extends O (plane K x y) z)
    (p : w ∈ U) (e : Extends O (plane K x y ⊔ K ∙ z) w) : Nat.card (PolarPoint O) < A.index := by
  letI : Nonempty (PolarPoint O) := ⟨Point.ofVec K n a⟩
  let I := Fin (Nat.card K ^ (finrank K V - 3))
  let J := Fin (Nat.card K ^ (finrank K V - 4))
  choose f hf using fun X : PolarPoint O =>
    many_extensions O hi (K ∙ X.vec) 1 (size_line K X.vec) (by decide)
  choose l hl using fun (X : PolarPoint O) (i : I) =>
    many_extensions O hi (plane K X.vec (f X i)) 2 (plane_size K _ _) (by decide)
  have reach (u : PolarPoint O × I × J) :
      ∃ g : Derived O, g.val x = u.1.vec ∧ g.val y = f u.1 u.2.1 ∧
        g.val z = l u.1 u.2.1 u.2.2 :=
    sing_three hi n u.1.nz a u.1.good b (hf _ _) c (hl _ _ _)
  choose g gx gy gz using reach
  let D : Submodule K V := plane K x y ⊔ K ∙ z
  have hd : finrank K D ≤ 3 := (grow _ _).trans (by have := plane_size K x y; omega)
  have dx : x ∈ D := Submodule.mem_sup_left (Submodule.mem_sup_left (mem_span_singleton_self _))
  have dy : y ∈ D := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_span_singleton_self _))
  have dz : z ∈ D := Submodule.mem_sup_right (mem_span_singleton_self _)
  obtain ⟨u,fix,inj⟩ := fourth hi hd e
  let L := Option (Fin (Nat.card K ^ (finrank K V - 5)))
  let act (i : (PolarPoint O × I × J) × L) := g i.1 * u i.2
  have bound := orbit_bound s act ![x,y,z,w] (by
    intro j
    fin_cases j
    · exact m
    · exact r
    · exact q
    exact p) (by
    rintro ⟨⟨X,i,k⟩,α⟩ ⟨⟨Y,j,t⟩,β⟩ eq
    have same (v : V) (h : v ∈ D)
        (hv : (g (X,i,k)).val ((u α).val v) = (g (Y,j,t)).val ((u β).val v)) :
        (g (X,i,k)).val v = (g (Y,j,t)).val v := by rwa [fix α _ h,fix β _ h] at hv
    have u₁ := (gx _).symm.trans ((same _ dx (eq 0)).trans (gx _))
    have v := (gy _).symm.trans ((same _ dy (eq 1)).trans (gy _))
    have w' := (gz _).symm.trans ((same _ dz (eq 2)).trans (gz _))
    have a : X = Y := Point.vec_injective u₁
    subst Y
    have b : i = j := (f X).injective v
    subst j
    have c : k = t := (l X i).injective w'
    subst t
    exact Prod.ext rfl (inj ((g (X,i,k)).val.injective (eq 3))))
  have size : Nat.card L = Nat.card K ^ (finrank K V - 5) + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,size] at bound
  apply Nat.lt_of_mul_lt_mul_right
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self (Nat.card K ^ (finrank K V - 5))) ?_) bound)
  · rw [mul_assoc,←pow_add,←pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.card_pos (by omega))
  exact Nat.mul_pos Nat.card_pos (Nat.mul_pos (pow_pos Nat.card_pos _) (pow_pos Nat.card_pos _))

theorem higher_index (s : Preserves A U) (t : Totally O U) (d : 1 < finrank K U) :
    Nat.card (PolarPoint O) < A.index := by
  have u : U ≠ ⊥ := fun e => by rw [e,finrank_bot] at d; omega
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
  have e := (span_singleton_le_iff_mem x U).mpr m
  obtain ⟨y,r,v⟩ := larger e ((size_line K x).trans_lt d)
  have b := t.extends e r v
  by_cases k : finrank K U ≤ 3
  · exact pair_count hi s k m n (t.singular m) r b
  have l : plane K x y ≤ U := sup_le e ((span_singleton_le_iff_mem y U).mpr r)
  obtain ⟨z,q,w⟩ := larger l ((plane_size K x y).trans_lt (by omega))
  have j : (plane K x y ⊔ K ∙ z : Submodule K V) ≤ U := sup_le l ((span_singleton_le_iff_mem z U).mpr q)
  obtain ⟨u,p,g⟩ := larger j ((grow (plane K x y) z).trans_lt (by have := plane_size K x y; omega))
  exact four_count hi s t.small m n (t.singular m) r b q (t.extends l q w) p (t.extends j p g)

end QIso.Supplement.Recognition
