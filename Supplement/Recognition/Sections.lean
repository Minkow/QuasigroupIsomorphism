import Supplement.Recognition.Incidence

/-!
# Affine coordinates on a projective section

Delete one endpoint of the join. The remaining singular points
correspond exactly to parameters satisfying the singularity test.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {X Y Z : PolarPoint O} {x y : V}

abbrev SectionPts (X Y : PolarPoint O) := {Z // Between X Y Z ∧ Z ≠ X}

theorem Point.singular (X : PolarPoint O) (m : x ∈ X.line) : Singular O x := by
  obtain ⟨a,rfl⟩ := X.coord m
  exact X.good.scale a

theorem Point.outside {P : V → Prop} {X Y : Point K P} (h : X ≠ Y)
    (m : y ∈ Y.line) (n : y ≠ 0) : y ∉ X.line := fun k => h (X.same Y n k m)

theorem rep_join (a : x ≠ 0) (b : y ≠ 0) (m : x ∈ X.line) (n : y ∈ Y.line) :
    plane K X.vec Y.vec = plane K x y := by
  rw [plane,←X.span_eq,←Y.span_eq,X.span_of_mem a m,Y.span_of_mem b n]
  rfl

theorem section_parameter (a : x ≠ 0) (b : y ≠ 0) (m : x ∈ X.line) (n : y ∈ Y.line)
    (h : Between X Y Z) (d : Z ≠ X) :
    ∃ c : K, y+c•x ∈ Z.line := by
  rw [Between,rep_join a b m n] at h
  obtain ⟨i,j,e⟩ := coords h
  have k : j ≠ 0 := by
    intro t
    rw [t,zero_smul,add_zero] at e
    exact Point.distinct d (e ▸ X.line.smul_mem i m)
  have u := Z.line.smul_mem j⁻¹ Z.mem
  rw [←e,smul_add,inv_smul_smul₀ k,smul_smul,add_comm] at u
  exact ⟨_,u⟩

theorem parameter_out (m : x ∈ X.line) (k : y ∉ X.line) (a : K) : y+a•x ∉ X.line := by
  intro t
  exact k (by simpa only [add_sub_cancel_right] using X.line.sub_mem t (X.line.smul_mem a m))

theorem parameter_unique (a : x ≠ 0) (m : x ∈ X.line) (k : y ∉ X.line) {c d : K}
    (h : y+c•x ∈ Z.line) (t : y+d•x ∈ Z.line) : c = d := by
  have n : y+d•x ≠ 0 := fun e => parameter_out m k d (e.symm ▸ X.line.zero_mem)
  rw [Z.span_of_mem n t] at h
  obtain ⟨b,u⟩ := mem_span_singleton.mp h
  obtain ⟨f,w,l⟩ := functional k
  have eq := DFunLike.congr_arg f u
  rw [map_smul,map_add,map_add,map_smul,map_smul,w _ m,l,smul_zero,smul_zero,add_zero,
    smul_eq_mul,mul_one] at eq
  rw [eq,one_smul] at u
  exact smul_left_injective K a (add_left_cancel u.symm)

theorem section_card (a : x ≠ 0) (b : y ≠ 0) (m : x ∈ X.line) (n : y ∈ Y.line) (d : X ≠ Y) :
    Nat.card (SectionPts X Y) = Nat.card {c : K // Singular O (y+c•x)} := by
  let I := {c : K // Singular O (y+c•x)}
  have k := Point.outside d n b
  have nz (c : I) : y+c.val•x ≠ 0 :=
    fun e => parameter_out m k c.val (e.symm ▸ X.line.zero_mem)
  let f (c : I) : PolarPoint O := Point.ofVec K (nz c) c.property
  have mem (c : I) : y+c.val•x ∈ (f c).line := Point.ofVec_mem K _ _
  have ok (c : I) : Between X Y (f c) ∧ f c ≠ X := by
    refine ⟨(between_mem (nz c) (mem c)).mpr ?_,fun e => parameter_out m k c.val (e ▸ mem c)⟩
    rw [rep_join a b m n,add_comm]
    simpa only [one_smul] using in_plane c.val (1 : K) x y
  let j (c : I) : SectionPts X Y := ⟨f c,ok c⟩
  have inj : Function.Injective j := by
    intro c e u
    have v : f c = f e := congrArg Subtype.val u
    exact Subtype.ext (parameter_unique a m k (mem c) (v.symm ▸ mem e))
  have onto : Function.Surjective j := by
    rintro ⟨Z,h,r⟩
    obtain ⟨c,t⟩ := section_parameter a b m n h r
    let i : I := ⟨c,Z.singular t⟩
    exact ⟨i,Subtype.ext ((f i).same Z (nz i) (mem i) t)⟩
  exact (Nat.card_congr (Equiv.ofBijective j ⟨inj,onto⟩)).symm

theorem orth_card (a : X ≠ Y) (h : Orth X Y) :
    Nat.card (SectionPts X Y) = Nat.card K := by
  rw [section_card X.nz Y.nz X.mem Y.mem a]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun c =>
    Y.good.add (X.good.scale c) (by rw [O.B.scale,h.flip,mul_zero]))

end QIso.Supplement.Recognition
