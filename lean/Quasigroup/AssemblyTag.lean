import Quasigroup.AssemblyRows

/-! One bin for each ordered pair of alphabet types. A token retains the row type, the column type and the actual rectangular map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts Cluster
universe u v w s t i j l
variable {I : Type v} {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]

abbrev Matrix (i j : I) := V j →+ (V i →+ ZMod (p i))

abbrev Token := Σ i j, Matrix (V := V) p i j

def tag (i j : I) : Matrix (V := V) p i j ↪ Token (V := V) p where
  toFun L := ⟨i,j,L⟩
  inj' := fun _ _ h => by simpa using h

def bin (S : Finset (Token (V := V) p)) (i j : I) :=
  S.preimage (tag p i j) (tag p i j).injective.injOn

theorem in_bin {S : Finset (Token (V := V) p)} {i j : I} {L : Matrix (V := V) p i j} :
    L ∈ bin p S i j ↔ tag p i j L ∈ S := mem_preimage

theorem bin_size (S : Finset (Token (V := V) p)) (i j : I) :
    (bin p S i j).card ≤ S.card := by
  apply card_le_card_of_injOn (tag p i j)
  · exact fun _ h => (in_bin p).mp h
  exact (tag p i j).injective.injOn

variable {W : I → Type t} [∀ i, AddCommGroup (W i)] (b : ∀ i, V i ≃+ W i)

def switch : Token (V := V) p → Token (V := W) p
  | ⟨i,j,L⟩ => tag p i j (act (b j) (out p b i) L)

theorem switch_inj : Function.Injective (switch p b) := by
  suffices Function.LeftInverse (switch p (fun i => (b i).symm)) (switch p b) from this.injective
  rintro ⟨i,j,L⟩
  change tag p i j ((act (b j) (out p b i)).symm (act (b j) (out p b i) L)) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem bin_move (S : Finset (Token (V := V) p)) (i j : I) :
    Paired (b j) (out p b i) (bin p S i j) (bin p (S.image (switch p b)) i j) := by
  intro L
  rw [in_bin,in_bin]
  change tag p i j L ∈ S ↔ switch p b (tag p i j L) ∈ S.image (switch p b)
  refine ⟨mem_image_of_mem _,fun h => ?_⟩
  obtain ⟨u,k,v⟩ := mem_image.mp h
  exact switch_inj p b v ▸ k

end QIso.Assembly

