import Quasigroup.AlignmentMarginals
import Quasigroup.AlignmentReindex

/-! A recognized constituent fits a fresh marginal supplied with the original module action. This step transfers the projective input without adding a second classification law. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Gluing
variable {Q : Problem.{u,v,w} p} {L : Subgroup Q.Marginal}
  {R : Subgroup Q.flip.Marginal}
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000

variable {P : Problem.{u,v,w} p} {N : Subgroup P.Marginal}
  (T : Clifford.Realization N)
  (f : Q.G →* N) (b : Q.X ≃+ T.E.U)
  (onto : Function.Surjective f) (eqn : ∀ g x, b (g • x) = T.E.act (f g) (b x))

include eqn in
theorem actions :
    Linear (row Q) f (action (total Q)) T.E.act := ⟨b,eqn⟩

include eqn onto in
theorem display : ∃ D : Clifford.View T.E (total Q), ∀ g, D.group (row Q g) = f g := by
  have z : (row Q).ker = f.ker := by
    ext g
    simpa only [MonoidHom.mem_ker,map_one] using
      (actions T f b eqn).eq_iff (row_inj Q) T.faithful g 1
  obtain ⟨e,a⟩ := reindex (full Q) onto z
  have m (g : total Q) (x : Q.X) : b (action (total Q) g x) = T.E.act (e g) (b x) := by
    obtain ⟨g,rfl⟩ := full Q g
    rw [row_apply,a,eqn]
  exact ⟨⟨e,b,m⟩,a⟩

include eqn onto in
theorem present (q : Quasi N) (split : T.Split)
    (high : p^(35 * Module.finrank (ZMod p) T.E.U) < Nat.card N) :
    Large (total Q) ∧ (center (total Q)).comap (row Q) = (center N).comap f := by
  obtain ⟨D,h⟩ := display T f b onto eqn
  exact ⟨D.large q split high,centers D.group h⟩

end QIso.Alignment

