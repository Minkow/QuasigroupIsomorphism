import Quasigroup.AssemblySeeds
import Quasigroup.AssemblySheet

/-! Repeated occurrences of the same alphabet are transported by one common bijection. Passing to the union of the block lists therefore commutes with every genuine transport. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts Cluster
universe u v w s t i j l
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
variable [∀ i, Module (ZMod (p i)) (V i)]
  {J : Type s} [Fintype J] [DecidableEq J] (k : J → I)
  {A : Type u} [AddCommGroup A] (e : A ≃+ (∀ j, V (k j)))
  (M : ∀ j, Finset (A →+ (V (k j) →+ ZMod (p (k j)))))
variable {W : I → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
  {U : Type l} [AddCommGroup U] (f : U ≃+ (∀ j, W (k j)))
  (N : ∀ j, Finset (U →+ (W (k j) →+ ZMod (p (k j)))))
  (a : A ≃+ U) (b : ∀ i, V i ≃+ W i)
  (h : Aligned e f a (fun j => b (k j)))

include h

theorem rect_move (F : Form A) :
    rectangle (V := W) p k f (castForm a F) =
    (rectangle (V := V) p k e F).image (switch p b) := by
  rw [rectangle,rectangle,image_image]
  apply image_congr
  rintro ⟨i,j⟩ _
  exact congrArg (tag p (k i) (k j))
    (cast_entry e (fun j => p (k j)) f a (fun j => b (k j)) h i j F)

theorem sheet_move (pair : ∀ j, Paired a (out p b (k j)) (M j) (N j)) :
    sheet (V := W) p k f N = (sheet (V := V) p k e M).image (switch p b) := by
  rw [sheet,sheet,seed_move e (fun j => p (k j)) f a (fun j => b (k j)) h M N pair,
    biUnion_image,image_biUnion]
  exact biUnion_congr rfl (fun X _ => rect_move p k e f a b h X)

end QIso.Assembly

