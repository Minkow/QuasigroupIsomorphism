import Quasigroup.FlagScanDeck
import Quasigroup.PhaseScanMatrix

/-! Product and disjoint-union enumerations carry proofs of uniqueness. Filtering by a verified Boolean test allows the output deck to contain proof-carrying positions without a duplicate pass. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {X : Type u} {Y : Type v} {K : Type t} {D : K → Type l}

def product (A : Deck X) (B : Deck Y) : Deck (X × Y) :=
  letI := A.dec
  letI := B.dec
  ⟨inferInstance,A.entries.product B.entries,fun _ =>
    List.mem_product.mpr ⟨A.all _,B.all _⟩,A.once.product B.once⟩

def sum (A : Deck X) (B : Deck Y) : Deck (X ⊕ Y) := by
  letI := A.dec
  letI := B.dec
  refine ⟨inferInstance,A.entries.map Sum.inl ++ B.entries.map Sum.inr,?_,?_⟩
  · rintro (x|y)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x,A.all _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,B.all _,rfl⟩)
  refine (A.once.map Sum.inl_injective).append (B.once.map Sum.inr_injective) ?_
  intro i hi hj
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,_,e⟩ := List.mem_map.mp hj
  contradiction

def sigma (C : Deck K) (A : ∀ k, Deck (D k)) : Deck (Σ k, D k) := by
  letI := C.dec
  letI : ∀ k, DecidableEq (D k) := fun k => (A k).dec
  refine ⟨inferInstance,C.entries.flatMap (fun k => (A k).entries.map (Sigma.mk k)),?_,?_⟩
  · rintro ⟨k,x⟩
    exact List.mem_flatMap.mpr ⟨k,C.all _,List.mem_map.mpr ⟨x,(A k).all _,rfl⟩⟩
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => (A k).once.map (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2),?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.mp C.once)
  intro i j ne x hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,e⟩ := List.mem_map.mp hy
  exact ne (Sigma.mk.inj e).1.symm

def restrict (A : Deck X) (M : X → Prop) (f : X → Bool) (h : ∀ x, f x = true ↔ M x) :
    Deck {x // M x} := by
  letI := A.dec
  let L := A.entries.filter f
  have z : ∀ x ∈ L, M x := fun x m => (h x).mp (List.mem_filter.mp m).2
  refine ⟨inferInstance,L.attachWith M z,fun x => (List.mem_attachWith z x).mpr
    (List.mem_filter.mpr ⟨A.all _,(h _).mpr x.property⟩),?_⟩
  exact List.Nodup.pmap (fun _ _ _ _ e => congrArg Subtype.val e) (A.once.filter f)

def tuples (A : Deck I) : Deck (Eight I) :=
  let t := product A A
  let f := product t t
  product f f

end QIso.VectorModel

