import Quasigroup.AssemblyProjection

/-! Each rectangular block determines a restriction of a character map. The full family separates forms, and image size never increases on restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]

def entry (i j : I) : Form A →+ (V j →+ (V i →+ ZMod (p i))) :=
  AddMonoidHom.mk' (fun B => (P e p i).comp (B.comp (put e j))) (by
    intro B C
    ext x
    simp only [AddMonoidHom.comp_apply,AddMonoidHom.add_apply,map_add])

omit [Fintype I] in
theorem read (i j : I) (B : Form A) (x : V j) (y : V i) :
    primitive (p i) (entry e p i j B x y) = B (put e j x) (put e i y) :=
  P_eval e p i _ _

theorem ext {B C : Form A}
    (h : ∀ i j, entry e p i j B = entry e p i j C) : B = C := by
  apply axis_ext e
  intro j x
  apply separates e p
  exact fun i => DFunLike.congr_fun (h i j) x

open Cluster
omit [Fintype I] in
theorem subvolume [Fintype A] [∀ i, Fintype (V i)] (i j : I) (B : Form A) :
    volume (entry e p i j B) ≤ volume B := by
  rw [← count,← count]
  refine le_trans (b := ((univ.image B).image (P e p i)).card) (card_le_card ?_) card_image_le
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ (put e j x)))

end QIso.Assembly

