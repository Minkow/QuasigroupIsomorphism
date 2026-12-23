import Quasigroup.ClusterPack

/-! The intrinsic partition uses only pairwise image sizes. Neither a packing nor a basis is used to define it. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]

variable {A : Finset (X →+ Y)} {R : ℕ}

def linked (R : ℕ) : A → A → Prop :=
  Relation.EqvGen (fun f g => volume (f.val-g.val) ≤ R^2)

def piece (R : ℕ) (f : A) : Finset (X →+ Y) := A.attach.filter (linked R f) |>.image Subtype.val

def parts (A : Finset (X →+ Y)) (R : ℕ) := A.attach.image (piece R)

theorem slot_iff {L : X →+ Y} {f : A} :
    L ∈ piece R f ↔ ∃ g : A, linked R f g ∧ g.val = L := by
  simp only [piece,mem_image,mem_filter,mem_attach,true_and]

theorem center_mem (f : A) (R : ℕ) : f.val ∈ piece R f :=
  slot_iff.mpr ⟨f,.refl _,rfl⟩

theorem connected {f g : A} (h : linked R f g) : piece R f = piece R g := by
  ext L
  rw [slot_iff,slot_iff]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,.trans _ _ _ (.symm _ _ h) hx,e⟩,
    fun ⟨x,hx,e⟩ => ⟨x,.trans _ _ _ h hx,e⟩⟩

theorem common {L : X →+ Y} {f g : A} (h : L ∈ piece R f) (k : L ∈ piece R g) :
    piece R f = piece R g := by
  obtain ⟨x,hx,rfl⟩ := slot_iff.mp h
  obtain ⟨y,hy,e⟩ := slot_iff.mp k
  have a := Subtype.ext e
  subst y
  exact connected (.trans _ _ _ hx (.symm _ _ hy))

theorem member {S : Finset (X →+ Y)} (h : S ∈ parts A R) : S.Nonempty ∧ S ⊆ A := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  refine ⟨⟨_,center_mem f R⟩,?_⟩
  intro L v
  obtain ⟨g,_,rfl⟩ := slot_iff.mp v
  exact g.property

theorem partition {L : X →+ Y} (h : L ∈ A) (R : ℕ) : ∃! S, S ∈ parts A R ∧ L ∈ S := by
  let f : A := ⟨L,h⟩
  refine ⟨piece R f,⟨mem_image_of_mem _ (mem_attach _ _),center_mem f R⟩,?_⟩
  rintro S ⟨m,hS⟩
  obtain ⟨g,_,rfl⟩ := mem_image.mp m
  exact common hS (center_mem f R)

end QIso.Cluster

