import Quasigroup.WindowCover

/-!
# Bounded extensions using differences of letters

The trial bound is measured in bits of index. An intersection can
contain too few short generators. We replace it by the least space
containing the base and all differences in the intersection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {X : Ω → G} {p r : ℕ} {C D E A B : Set G}

def orderBits (C : Set G) := Real.logb 2 C.ncard

theorem Space.code_order (S : W.Space V r) : orderBits S.code = logOrder V := by
  rw [orderBits,S.code_card,logOrder]

theorem length.order_pos (hc : W.length r C) : 0 < C.ncard := by
  obtain ⟨_,_,_,S,rfl⟩ := hc
  rw [S.code_card]
  exact Nat.card_pos

theorem length.finite (hc : W.length r C) : C.Finite :=
  Set.finite_of_ncard_pos hc.order_pos

theorem length.order_le (hc : W.length r C) (hd : W.length r D) (le : C ⊆ D) :
    orderBits C ≤ orderBits D :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hc.order_pos)
    (Nat.cast_le.mpr (Set.ncard_le_ncard le hd.finite))

theorem length.first (hc : W.length r C) (S : W.Space V r) (le : C ⊆ S.code)
    (room : r ≤ W.radius) : ∃ U : AddSubgroup V, (S.restrict U).code = C := by
  obtain ⟨_,_,_,T,rfl⟩ := hc
  exact ⟨_,(S.cut_code T room room).trans (Set.inter_eq_right.mpr le)⟩

theorem length.strict (hc : W.length r C) (hd : W.length r D) (lt : C < D)
    (room : r ≤ W.radius) : 1+orderBits C ≤ orderBits D := by
  obtain ⟨_,_,_,S,rfl⟩ := hd
  obtain ⟨U,rfl⟩ := hc.first S lt.le room
  have he : U < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    apply lt.ne
    rw [e]
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i,trivial⟩,rfl⟩
  have h := bits_strict he
  unfold bits at h
  rw [AddSubgroup.card_top] at h
  rwa [Space.code_order,S.code_order]

def directionCode (W : Window G) (X : Ω → G) (a : Ω × Ω) := W.view (X a.1 - X a.2)

def hits (W : Window G) (X : Ω → G) (D : Set G) :=
  Set.range (W.directionCode X) ∩ D

/-- A least feasible superset of the base and the chosen directions. -/
structure Hull (W : Window G) (r : ℕ) (C P D : Set G) : Prop where
  ok : W.length r D
  base : C ⊆ D
  contains : P ⊆ D
  least : ∀ E, W.length r E → C ⊆ E → P ⊆ E → D ⊆ E

theorem Hull.unique {P : Set G} (h : W.Hull r C P D) (k : W.Hull r C P E) : D = E :=
  Set.Subset.antisymm (h.least _ k.ok k.base k.contains) (k.least _ h.ok h.base h.contains)

theorem length.hull (hd : W.length r D) (hr : r ≤ W.radius) (b : C ⊆ D)
    {P : Set G} (sub : P ⊆ D) : ∃ E, W.Hull r C P E ∧ E ⊆ D := by
  let F := {E : Set G | W.length r E ∧ C ⊆ E ∧ P ⊆ E ∧ E ⊆ D}
  have fin : F.Finite := hd.finite.powerset.subset fun E h => h.2.2.2
  obtain ⟨E,⟨he,h₁,h₂,h₃⟩,hm⟩ := fin.exists_minimalFor id F ⟨D,hd,b,sub,le_rfl⟩
  refine ⟨E,⟨he,h₁,h₂,?_⟩,h₃⟩
  intro B hb bc bp
  have hi : E ∩ B ∈ F :=
    ⟨he.inter hb hr,Set.subset_inter h₁ bc,Set.subset_inter h₂ bp,Set.inter_subset_left.trans h₃⟩
  exact (show E ⊆ E ∩ B from hm hi Set.inter_subset_left).trans Set.inter_subset_right

structure Trial (W : Window G) (X : Ω → G) (r : ℕ) (C D : Set G) : Prop where
  hull : W.Hull r C (W.hits X D) D
  limit : orderBits D - orderBits C ≤ (r:ℝ)

theorem Trial.base (hc : W.length r C) : W.Trial X r C C :=
  ⟨⟨hc,le_rfl,Set.inter_subset_right,fun _ _ le _ => le⟩,by simp⟩

variable [Fintype Ω] [Nonempty Ω]
namespace Selection
variable (Q : W.Selection X r)

include Q
theorem cheaper (hd : W.length r D) (he : W.length r E) (sub : E ⊆ D)
    (keep : W.hits X D ⊆ E) :
    W.price X E ≤ W.price X D ∧ (W.price X E = W.price X D → E = D) := by
  have hr := Q.room
  have hl := Q.large
  have ee : (Law.uniform Ω).ent (W.blockOf X E) = (Law.uniform Ω).ent (W.blockOf X D) := by
    apply Law.change
    intro a b
    rw [he.rel Q.letters.short (by omega) (by omega),hd.rel Q.letters.short (by omega) (by omega)]
    exact ⟨fun h => sub h,fun h => keep ⟨⟨(a,b),rfl⟩,h⟩⟩
  simp only [price,ee]
  have hle := he.order_le hd sub
  unfold orderBits at hle
  refine ⟨by linarith,fun eq => ?_⟩
  apply (show E ≤ D from sub).eq_or_lt.resolve_right
  intro lt
  have h := he.strict hd lt (by omega)
  unfold orderBits at h
  linarith

theorem replacement (hd : W.length r D) (sub : C ⊆ D)
    (small : orderBits D-orderBits C ≤ r) :
    ∃ E, W.Trial X r C E ∧ E ⊆ D ∧ W.price X E ≤ W.price X D ∧
      (W.price X E = W.price X D → E = D) := by
  have := Q.room
  obtain ⟨E,hull,le⟩ := hd.hull (by omega) sub (show W.hits X D ⊆ D from Set.inter_subset_right)
  have ee : W.hits X D = W.hits X E :=
    Set.Subset.antisymm (Set.subset_inter Set.inter_subset_left hull.contains)
      (Set.inter_subset_inter_right _ le)
  refine ⟨E,⟨?_,by linarith [hull.ok.order_le hd le]⟩,le,Q.cheaper hd hull.ok le hull.contains⟩
  rwa [← ee]

theorem replace_inter (ha : W.length r A) (le : C ⊆ A) (h : W.Trial X r C D) :
    ∃ E, W.Trial X r C E ∧ W.price X E ≤ W.price X (D ∩ A) := by
  have := Q.room
  have hi := h.hull.ok.inter ha (by omega)
  obtain ⟨E,he,_,hp,_⟩ := Q.replacement hi (Set.subset_inter h.hull.base le)
    (by linarith [h.limit,hi.order_le h.hull.ok Set.inter_subset_left])
  exact ⟨E,he,hp⟩

end Selection
end QIso.Entropy.Window
