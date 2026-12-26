import Supplement.Recognition.LinearGraphs

/-!
# The ordinary projective point action

Two distinct points can be matched in order. The unipotent witness
fixes the line pointwise and the quotient elementwise.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

abbrev OrdinaryPoint (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  Point K (fun _ : V => True)

theorem ordinary_admits (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    Admits (Special K V) (fun _ => True) := fun _ _ _ => trivial

variable {G : Type u} [Group G]

def Doubly {X : Type v} (ρ : G →* Equiv.Perm X) : Prop :=
  ∀ x y z w : X, x ≠ y → z ≠ w → ∃ g, ρ g x = z ∧ ρ g y = w

abbrev ordinaryAction (C : Cover (Special K V) G) := C.act (ordinary_admits K V)

theorem line_size (X : OrdinaryPoint K V) : finrank K X.line = 1 := by
  rw [X.span_eq,finrank_span_singleton X.nz]

abbrev lineGroup (X : OrdinaryPoint K V) := flagGroup (Special K V) (show X.line ≤ ⊤ from le_top)

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 2 < finrank K V)
include hi

omit [Finite K] in
theorem ordinary_nonempty : Nonempty (OrdinaryPoint K V) := by
  obtain ⟨x,n⟩ := outside (U := (⊥ : Submodule K V)) (by rw [finrank_bot]; omega)
  exact ⟨Point.ofVec K (mt (Submodule.mem_bot K).mpr n) trivial⟩

include p
variable (C : Cover (Special K V) G)

omit hi in
theorem ordinary_transitive (size : 2 < finrank K V ∨ 3 < Nat.card K) :
    Transitive (ordinaryAction C) := by
  intro X Y
  obtain ⟨g,_,c,_,s⟩ := linear_match p size (U := ⊥) (x := X.vec) (y := Y.vec)
    (by rw [mem_bot]; exact X.nz) (by rw [mem_bot]; exact Y.nz)
  exact ⟨_,C.hit _ g X.nz X.mem (by rw [s]; exact Y.line.smul_mem c Y.mem)⟩

theorem ordinary_doubly : Doubly (ordinaryAction C) := by
  intro X Y Z W h k
  obtain ⟨g,_,c,_,gx⟩ := linear_match p (Or.inl hi) (U := ⊥) (x := X.vec) (y := Z.vec)
    (by rw [mem_bot]; exact X.nz) (by rw [mem_bot]; exact Z.nz)
  have z : g.val X.vec ∈ Z.line := by rw [gx]; exact Z.line.smul_mem c Z.mem
  have n : g.val Y.vec ∉ Z.line := by
    intro m
    have a := C.hit (ordinary_admits K V) g Y.nz Y.mem m
    have b := C.hit (ordinary_admits K V) g X.nz X.mem z
    exact h ((C.act _ _).injective (b.trans a.symm))
  obtain ⟨r,fix,d,_,move⟩ := linear_match p (Or.inl hi) n (Point.distinct k.symm)
  refine ⟨_,C.hit _ (r*g) X.nz X.mem ?_,C.hit _ (r*g) Y.nz Y.mem ?_⟩
  · change r.val (g.val X.vec) ∈ Z.line
    rw [fix _ z]
    exact z
  change r.val (g.val Y.vec) ∈ W.line
  rw [move]
  exact W.line.smul_mem d W.mem

theorem line_witness (X : OrdinaryPoint K V) {U : Submodule K V} (l : X.line ≤ U)
    {y : V} (n : y ∉ U) : ∃ g : lineGroup X, g.val.val y ≠ y ∧ ∀ z ∈ U, g.val.val z = z := by
  obtain ⟨f,t,r⟩ := functional n
  obtain ⟨g,h⟩ := transvection p hi X.vec f (t _ (l X.mem))
  have fixed (z : V) (m : z ∈ U) : g.val z = z := by rw [h,t z m,zero_smul,add_zero]
  have mem : g ∈ lineGroup X := by
    refine ⟨fun _ _ => trivial,?_,?_⟩
    · intro v _
      rw [h,add_sub_cancel_left]
      exact X.line.smul_mem _ X.mem
    intro v m
    rw [fixed v (l m),sub_self]
    exact Submodule.zero_mem _
  refine ⟨⟨g,mem⟩,?_,fixed⟩
  change g.val y ≠ y
  rw [h,r,one_smul]
  exact fun e => X.nz (add_eq_left.mp e)

theorem line_large (X : OrdinaryPoint K V) : 2 < Nat.card (lineGroup X) := by
  letI := Implementer.finiteLinear K V
  have d := line_size X
  obtain ⟨y,n⟩ := outside (U := X.line) (by omega)
  obtain ⟨g,m,_⟩ := line_witness p hi X le_rfl n
  obtain ⟨z,k⟩ := outside ((grow X.line y).trans_lt (by omega))
  obtain ⟨f,l,h⟩ := line_witness p hi X le_sup_left k
  have v := h y (Submodule.mem_sup_right (mem_span_singleton_self _))
  exact three (x := g) (y := f) (z := 1) (fun e => m (e.symm ▸ v))
    (fun e => m (by rw [e]; rfl)) (fun e => l (by rw [e]; rfl))

theorem ordinary_local [Finite G] (X : OrdinaryPoint K V) :
    Local p (stab (ordinaryAction C) X) :=
  C.flag_local _ X p le_top (fun _ _ _ _ => trivial) (line_large p hi X)

end QIso.Supplement.Recognition
