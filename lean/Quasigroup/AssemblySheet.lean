import Quasigroup.AssemblyTag

/-! All slots with the same kind use the same bin. The two orientations refer to the form itself and its transpose. -/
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

def rectangle (F : Form A) :=
  univ.image (fun ij : J × J => tag (V := V) p (k ij.1) (k ij.2)
    (entry e (fun j => p (k j)) ij.1 ij.2 F))

def sheet := (seeds e (fun j => p (k j)) M).biUnion (rectangle (V := V) p k e)

theorem in_sheet {F : Form A} (u : F ∈ seeds e (fun j => p (k j)) M) (i j : J) :
    entry e (fun j => p (k j)) i j F ∈ bin p (sheet (V := V) p k e M) (k i) (k j) := by
  apply (in_bin p).mpr
  exact mem_biUnion.mpr ⟨F,u,mem_image_of_mem _ (mem_univ (i,j))⟩

omit [DecidableEq J] [∀ i, Module (ZMod (p i)) (V i)] in
theorem seed_count {m : ℕ} (c : ∀ j, (M j).card ≤ m) :
    (seeds e (fun j => p (k j)) M).card ≤ 2*(Fintype.card J*m) := by
  let H := raw e (fun j => p (k j)) M
  have z : H.card ≤ Fintype.card J*m := by
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ fun j _ => card_image_le.trans (c j)
  rw [two_mul]
  exact card_union_le _ _ |>.trans (Nat.add_le_add z (card_image_le.trans z))

theorem sheet_count {m : ℕ} (c : ∀ j, (M j).card ≤ m) :
    (sheet (V := V) p k e M).card ≤ Fintype.card J*(2*(Fintype.card J)^2)*m := by
  calc
    _ ≤ (seeds e (fun j => p (k j)) M).card*(Fintype.card J)^2 := by
      apply card_biUnion_le_card_mul
      intro F _
      exact card_image_le.trans_eq (by rw [card_univ,Fintype.card_prod,sq])
    _ ≤ 2*(Fintype.card J*m)*(Fintype.card J)^2 :=
      Nat.mul_le_mul_right _ (seed_count p k e M c)
    _ = _ := by ring

end QIso.Assembly

