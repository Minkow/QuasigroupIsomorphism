import Supplement.Recognition.Cosets
import Supplement.Recognition.Singular

/-!
# Points represented by one-dimensional subspaces
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule
universe v

@[ext] structure Point (K : Type v) [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    (P : V → Prop) where
  line : Submodule K V
  witness : ∃ x : V, x ≠ 0 ∧ P x ∧ line = K ∙ x

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] {P : V → Prop}

namespace Point
variable (X Y : Point K P)

instance [Finite V] : Finite (Point K P) :=
  Finite.of_injective (fun X : Point K P => (X.line : Set V))
    (fun _ _ e => Point.ext (SetLike.coe_injective e))

def vec : V := X.witness.choose

theorem nz : X.vec ≠ 0 := X.witness.choose_spec.1
theorem good : P X.vec := X.witness.choose_spec.2.1
theorem span_eq : X.line = K ∙ X.vec := X.witness.choose_spec.2.2

theorem mem : X.vec ∈ X.line := by rw [X.span_eq]; exact mem_span_singleton_self _

theorem coord {x : V} (h : x ∈ X.line) : ∃ a : K, a • X.vec = x :=
  mem_span_singleton.mp (X.span_eq ▸ h)

theorem span_of_mem {x : V} (n : x ≠ 0) (h : x ∈ X.line) : X.line = K ∙ x := by
  obtain ⟨a,rfl⟩ := X.coord h
  have k : a ≠ 0 := fun e => n (by rw [e,zero_smul])
  apply le_antisymm
  · rw [X.span_eq]
    exact (span_singleton_le_iff_mem _ _).mpr (mem_span_singleton.mpr ⟨a⁻¹,inv_smul_smul₀ k _⟩)
  exact (span_singleton_le_iff_mem _ _).mpr (X.line.smul_mem a X.mem)

theorem same {x : V} (n : x ≠ 0) (m : x ∈ X.line) (h : x ∈ Y.line) : X = Y :=
  Point.ext ((X.span_of_mem n m).trans (Y.span_of_mem n h).symm)

theorem vec_injective : Function.Injective (vec : Point K P → V) :=
  fun x y e => x.same y x.nz x.mem (e.symm ▸ y.mem)

theorem distinct {X Y : Point K P} (h : X ≠ Y) : X.vec ∉ Y.line :=
  fun m => h (X.same Y X.nz X.mem m)

def ofVec (K : Type v) [Field K] [Module K V] {x : V} (n : x ≠ 0) (p : P x) :
    Point K P := ⟨K ∙ x,x,n,p,rfl⟩

theorem ofVec_mem (K : Type v) [Field K] [Module K V] {x : V} (n : x ≠ 0) (p : P x) :
    x ∈ (ofVec K n p).line := mem_span_singleton_self _

theorem ofVec_eq {x : V} (n : x ≠ 0) (p : P x) (m : x ∈ X.line) : ofVec K n p = X :=
  (ofVec K n p).same X n (ofVec_mem K n p) m

theorem transfer {x y : V} (nx : x ≠ 0) (ny : y ≠ 0)
    (a : x ∈ X.line) (b : y ∈ Y.line) (e : X = Y) :
    ∃ c : K, c ≠ 0 ∧ x = c • y := by
  rw [e,Y.span_of_mem ny b] at a
  obtain ⟨c,t⟩ := mem_span_singleton.mp a
  exact ⟨c,fun z => nx (by rw [←t,z,zero_smul]),t.symm⟩

theorem count (K : Type v) [Field K] [Module K V] (P : V → Prop)
    (scale : ∀ {x}, P x → ∀ c : K, P (c • x)) :
    Nat.card {x : V // x ≠ 0 ∧ P x} = Nat.card (Point K P) * Nat.card Kˣ := by
  let f (a : Point K P × Kˣ) : {x : V // x ≠ 0 ∧ P x} :=
    ⟨a.2.val • a.1.vec,smul_ne_zero a.2.ne_zero a.1.nz,scale a.1.good _⟩
  have i : Function.Injective f := by
    rintro ⟨L,u⟩ ⟨M,w⟩ e
    have t : u.val • L.vec = w.val • M.vec := congrArg Subtype.val e
    have l := L.same M (smul_ne_zero u.ne_zero L.nz) (L.line.smul_mem u.val L.mem)
      (t.symm ▸ M.line.smul_mem w.val M.mem)
    subst M
    exact Prod.ext rfl (Units.ext (smul_left_injective K L.nz t))
  have s : Function.Surjective f := by
    rintro ⟨x,n,p⟩
    let L : Point K P := ofVec K n p
    obtain ⟨a,t⟩ := L.coord (ofVec_mem K n p)
    have z : a ≠ 0 := fun h => n (by rw [←t,h,zero_smul])
    exact ⟨(L,Units.mk0 a z),Subtype.ext t⟩
  rw [←Nat.card_prod]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨i,s⟩)).symm

end Point
end QIso.Supplement.Recognition
