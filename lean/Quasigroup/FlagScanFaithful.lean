import Quasigroup.FlagScanBasis

/-! The computed vector list is a base for any faithful action on its prime-field space. Its length also supplies a sufficient binary order bound. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

namespace Deck
variable (A : Deck V) (f : Function.Injective (SmallSlot.action G V))
include f

theorem base (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    Sims.Base (⊤ : Subgroup G) A.vectors := by
  intro g _ h
  let imageOf (k : G) := (SmallSlot.action G V k).toAddMonoidHom.toZModLinearMap p
  have e : imageOf g = imageOf 1 := by
    apply (A.basis p).ext
    intro i
    change g • A.basis p i = (1:G) • A.basis p i
    rw [A.basis_eq,h _ (List.get_mem _ _),one_smul]
  exact f (AddEquiv.ext (fun x => DFunLike.congr_fun e x))

omit f in
theorem order (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    Nat.card V = p^A.vectors.length := by
  letI := A.present
  rw [A.length p,Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]

theorem bits (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    Nat.card G ≤ 2^((p.log2+1)*A.vectors.length^2) := by
  letI := A.present
  let a := SmallSlot.action G V
  let code := fun g : G => fun i => a g (A.basis p i)
  have inj : Function.Injective code := by
    intro g h r
    have eq : (a g).toAddMonoidHom.toZModLinearMap p =
        (a h).toAddMonoidHom.toZModLinearMap p := (A.basis p).ext (congrFun r)
    exact f (AddEquiv.ext fun x => DFunLike.congr_fun eq x)
  have t := Nat.card_le_card_of_injective code inj
  rw [Nat.card_fun,Nat.card_fin,A.order p,←pow_mul,←sq] at t
  rw [pow_mul]
  exact t.trans (Nat.pow_le_pow_left (Nat.lt_log2_self.le) _)

end Deck

end QIso.FlagScan

