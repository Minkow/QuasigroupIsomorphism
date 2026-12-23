import Quasigroup.CoarseExtension
import Quasigroup.FineExtension

/-! Keep the particular pair of slot indices when passing to a subextension or a characteristic quotient. The statement also applies to trivial coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {g : H} {i j : I}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 16500

def Match (D : Extension K π) (g : H) (i j : I) :=
  ∀ x, D.byLift g x i = 1 ↔ x j = 1

variable {M : I → Type*} [∀ i, Group (M i)] {G' H' : Type*}
    [Group G'] [Group H'] {π' : H' →* G'} {B : Extension M π'}

theorem induced (ρ : H' →* H) (f : ∀ i, M i →* K i)
    (compat : ∀ x, ρ (B.shift x) = D.shift (product f x))
    (inj : ∀ i, Function.Injective (f i)) {a : H'} (m : Match D (ρ a) i j) :
    Match B a i j := by
  intro x
  have eq := m (product f x)
  rw [← Extension.intertwine ρ f compat] at eq
  change f i (B.byLift a x i) = 1 ↔ f j (x j) = 1 at eq
  rwa [← map_one (f i),(inj i).eq_iff,← map_one (f j),(inj j).eq_iff] at eq

open Factors Diagonal
theorem layered (m : Match D g i j) (x : ∀ i, K i) :
    D.byLift g x i ∈ Active.layer K i ↔ x j ∈ Active.layer K j := by
  obtain ⟨e,h⟩ := Extension.identify (Pi.evalMonoidHom K j)
    ((Pi.evalMonoidHom K i).comp (D.byLift g).toMonoidHom) (eval_surj K j)
    ((eval_surj K i).comp (D.byLift g).surjective) m
  have v : e (x j) = D.byLift g x i := h x
  rw [← v,Active.layer,Active.layer,← Socle.selected_iso (prime K) e,Subgroup.mem_map_equiv,
    e.symm_apply_apply]

theorem above {Q : Type w} [Group Q] {q : H →* Q} (L : D.LayerQuotient q)
    (m : Match D g i j) : Match L.coarse (q g) i j := by
  intro z
  obtain ⟨x,rfl⟩ := representation z
  rw [← L.intertwine,Extension.lower_point,Extension.lower_point,layered m]

end QIso.FibreSlot

