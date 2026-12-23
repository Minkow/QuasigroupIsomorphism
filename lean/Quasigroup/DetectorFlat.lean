import Quasigroup.DetectorWord

/-! The common fixed part contributes the empty word. The prime-field structure of a section is recovered from the exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} (N : I → Space.{u,i} p H) {n : ℕ}

theorem section_torsion (p : ℕ) [Module (ZMod p) V] (R : Section H V X) :
    ∀ x : X, p • x = 0 := by
  intro x
  obtain ⟨v,h⟩ := R.onto x
  have e := R.nsmul h p
  rw [←Nat.cast_smul_eq_nsmul (ZMod p) p v,ZMod.natCast_self,zero_smul] at e
  exact R.unique e R.zero

theorem flat [Module (ZMod p) V] (d : Carrier R D) (sx : Simple H X)
    (fixed : ∀ g : H, ∀ x ∈ D, g • x = x) : Degree N n X := by
  letI := sx.1
  letI := AddCommGroup.zmodModule (section_torsion p R)
  have all (g : H) (x : X) : g • x = x := by
    obtain ⟨v,m,h⟩ := d.full x
    have e := R.equiv g h
    rw [fixed g v m] at e
    exact R.unique e h
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let f : ZMod p →+ X := AddMonoidHom.mk' (fun r => r • x) (fun _ _ => add_smul _ _ _)
  have fr : f.range = ⊤ := by
    refine (sx.2 _ ?_).resolve_left ?_
    · intro g y e; rwa [all]
    intro z
    apply hx
    exact AddSubgroup.mem_bot.mp (z.le (show x ∈ f.range from ⟨1,one_smul _ x⟩))
  refine ⟨[],Nat.zero_le _,⟨{
    rel := fun z y => f (ULift.down z) = y
    zero := map_zero f
    sub := ?_
    equiv := ?_
    unique := fun e k => e.symm.trans k
    onto := ?_ }⟩⟩
  · rintro a _ b _ rfl rfl
    exact map_sub f a.down b.down
  · rintro g z _ rfl
    exact (all g _).symm
  intro y
  obtain ⟨r,e⟩ := fr.ge (AddSubgroup.mem_top y)
  exact ⟨ULift.up r,e⟩

end QIso.Detector

