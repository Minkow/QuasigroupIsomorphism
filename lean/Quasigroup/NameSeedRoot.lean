import Quasigroup.NameSeedScan

/-! Restrict the saved point representative to the two root batches. Both inverse maps are obtained by scanning the actual embeddings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} {A : Profile P V} {B : Profile Q W}
    (a : Place A H H') (b : Place B K K') (o : Sheet H K)

def old : A.Root ≃ ↥H.S :=
  identifyRoot (fun x => ⟨a.i x.val,a.old x⟩)
    (fun _ _ h => Subtype.ext (a.i.injective (congrArg Subtype.val h)))
    (fun x => by
      obtain ⟨y,h⟩ := a.hit x.property
      exact ⟨y,Subtype.ext h⟩)

variable {g : Perm δ}

def restrict (p : g ∈ o.data.read.accepts) : A.Root ≃ B.Root :=
  ((old a).trans (Sweep.Run.actOn g (o.check g p).range)).trans (old b).symm

omit [Fintype δ]

theorem over (p : g ∈ o.data.read.accepts) (x : A.Root) :
    g (a.i x.val) = b.i (restrict a b o p x).val := by
  have e := (old b).apply_symm_apply (Sweep.Run.actOn g (o.check g p).range (old a x))
  exact (congrArg Subtype.val e).symm

theorem accepts (p : g ∈ o.data.read.accepts) : restrict a b o p ∈ (a.gate b o).accepts :=
  ⟨_,p,over a b o p⟩

theorem same {f : Perm δ} {p : g ∈ o.data.read.accepts} {u : f ∈ o.data.read.accepts}
    (h : ∀ x ∈ H.S, g x = f x) : restrict a b o p = restrict a b o u := by
  ext x
  apply b.i.injective
  rw [← over,← over,h _ (a.old x)]

end QIso.NameSeed

