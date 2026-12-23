import Quasigroup.AlignmentDisplay
import Quasigroup.CliffordPlain

/-! Use the common perfect group on two new tensor marginals with equality section and zero cocycle. The original two-slot hypothesis gives the natural or contragredient identification of the actual copies. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Alignment
open Subgroup Twins Moving BlockTest Separation
universe u v w z r
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {X : Type z} [AddCommGroup X] {Y : Type r} [AddCommGroup Y] {p : ℕ} [Fact p.Prime]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Gluing
variable {P S : Problem.{u,v,v} p} {N : Subgroup P.Marginal} {D : Subgroup S.Marginal}
  (T : Clifford.Realization N) (U : Clifford.Realization D)
  (f : G →* N) (g : G →* D)
  (a : Function.Surjective f) (b : Function.Surjective g)
  (q : Quasi N) (r : Quasi D)
  (x : T.Split) (y : U.Split)
  (high : p^(35 * Module.finrank (ZMod p) T.E.U) < Nat.card N)
  (tall : p^(35 * Module.finrank (ZMod p) U.E.U) < Nat.card D)
  (same : (center N).comap f = (center D).comap g)
  [Finite G] (pf : Perfect (⊤ : Subgroup G)) (law : ProjectiveLaw.{u,v,v} p)
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

include a b q r x y high tall same pf law

theorem fresh : Match f g T.E.act U.E.act p := by
  letI := DistribMulAction.compHom T.E.U (T.E.act.comp f)
  letI := DistribMulAction.compHom U.E.U (U.E.act.comp g)
  let Q := Clifford.plain p G T.E.U U.E.U
  have left := present (Q := Q) T f (AddEquiv.refl _) a (fun _ _ => rfl) q x high
  have right := present (Q := Q.flip) U g (AddEquiv.refl _) b (fun _ _ => rfl) r y tall
  have k : (center (total Q)).comap (row Q) = (center (total Q.flip)).comap (row Q.flip) :=
    left.2.trans (same.trans right.2.symm)
  have m := compare (Q := Q) law left.1 right.1 pf (row Q) (row Q.flip) (full Q) (full Q.flip) k
  rcases m with ⟨e,h⟩|⟨e,h⟩
  · exact Or.inl ⟨e,h⟩
  right
  refine ⟨e,fun z t => ?_⟩
  have d : dualAction p (action (total Q)) (row Q z) t = dualAction p T.E.act (f z) t := by
    apply AddMonoidHom.ext
    intro u
    change t (action (total Q) ((row Q z)⁻¹) u) = t (T.E.act (f z)⁻¹ u)
    rw [←map_inv,←map_inv]
    rfl
  rw [←d]
  exact h z t

theorem equal_kernels : f.ker = g.ker :=
  (fresh T U f g a b q r x y high tall same pf law).kernels T.faithful U.faithful

end QIso.Alignment

