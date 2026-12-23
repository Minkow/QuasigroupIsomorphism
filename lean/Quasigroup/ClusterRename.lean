import Quasigroup.MedianTransport
import Quasigroup.MedianOutput
import Quasigroup.ClusterTheorem

/-! Relabeling the bipartite graph of an additive map transports both its image size and its graph subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  (a : X ≃+ U) (b : Y ≃+ V) {A F : Finset (X →+ Y)} {B C : Finset (U →+ V)}
  {R : ℕ}

def act : (X →+ Y) ≃+ (U →+ V) where
  toFun f := b.toAddMonoidHom.comp (f.comp a.symm.toAddMonoidHom)
  invFun g := b.symm.toAddMonoidHom.comp (g.comp a.toAddMonoidHom)
  left_inv f := by ext x; simp
  right_inv g := by ext u; simp
  map_add' f g := by ext u; simp

theorem square (f : X →+ Y) (x : X) : act a b f (a x) = b (f x) := by
  change b (f (a.symm (a x))) = _
  rw [AddEquiv.symm_apply_apply]

theorem conjugate (f : X →+ Y) :
    Median.transport (a.prodCongr b) f.graph = (act a b f).graph := by
  ext ⟨u,v⟩
  obtain ⟨x,rfl⟩ := a.surjective u
  obtain ⟨y,rfl⟩ := b.surjective v
  rw [Median.transport,AddSubgroup.mem_map_equiv,AddMonoidHom.mem_graph,
    AddMonoidHom.mem_graph]
  change f (a.symm (a x)) = b.symm (b y) ↔ act a b f (a x) = b y
  rw [square,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,b.injective.eq_iff]

theorem image_size (f : X →+ Y) : volume (act a b f) = volume f := by
  have h (y : Y) : y ∈ f.range ↔ b y ∈ (act a b f).range := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨a x,square a b f x⟩
    rintro ⟨u,e⟩
    obtain ⟨x,rfl⟩ := a.surjective u
    exact ⟨x,b.injective ((square a b f x).symm.trans e)⟩
  exact (Nat.card_congr (b.toEquiv.subtypeEquiv h)).symm

theorem change_basis (f g : X →+ Y) :
    volume (act a b f - act a b g) = volume (f-g) := by
  rw [← map_sub,image_size]

def Paired (A : Finset (X →+ Y)) (B : Finset (U →+ V)) :=
  ∀ f, f ∈ A ↔ act a b f ∈ B

theorem middle [Fintype X] [Fintype Y] [Fintype U] [Fintype V] (h : Paired a b A B) :
    Median.transport (a.prodCongr b) (Median.middle A) = Median.middle B :=
  Median.natural (a.prodCongr b) (act a b).toEquiv h (fun f _ => conjugate a b f)

theorem turn (h : Paired a b A B) : Paired a.symm b.symm B A := by
  intro f
  obtain ⟨g,rfl⟩ := (act a b).surjective f
  change act a b g ∈ B ↔ (act a b).symm (act a b g) ∈ A
  rw [AddEquiv.symm_apply_apply,h _]

end QIso.Cluster

