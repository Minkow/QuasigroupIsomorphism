import Quasigroup.FibreScaleCurrent

/-! Composition of projections costs at most the sum of their kernel charges. The second projection need not be surjective onto the first kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable {X Y O : Type u} [Group X] [Group Y] [Group O] [Finite X] [Finite Y]
    {π : Y →* O} (f : X →* Y)

def link (π : Y →* O) : (π.comp f).ker →* π.ker :=
  (f.comp (π.comp f).ker.subtype).codRestrict _ fun x => x.property

def sub (π : Y →* O) : (link f π).ker →* f.ker :=
  ((π.comp f).ker.subtype.comp (link f π).ker.subtype).codRestrict _
    fun x => congrArg Subtype.val (show link f π x.val = 1 from x.property)

omit [Finite X] [Finite Y] in
theorem sub_inj : Function.Injective (sub f π) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h))

theorem chain_size : bits (π.comp f).ker ≤ bits f.ker + bits π.ker :=
  (Family.Funded.cost (link f π)).trans (add_le_add (bits_mono _ (sub_inj f)) le_rfl)

theorem chain_mass : xi (π.comp f).ker ≤ bits f.ker + xi π.ker :=
  (xi_le_extension (link f π)).trans (add_le_add
    ((xi_le_bits _).trans (bits_mono _ (sub_inj f))) le_rfl)

omit [Finite Y] in
theorem log_kernel {a : ℕ} (big : 2 ≤ n) (s : Nat.card f.ker ≤ n^(k*a)) :
    bits f.ker ≤ (a:ℝ)*k*(costLog n:ℝ) := by
  have p := s.trans (Nat.pow_le_pow_left (binary big) _)
  rw [←pow_mul] at p
  have t := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (Nat.card_pos (α := f.ker))) (Nat.cast_le.mpr p)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.logb_pow,Real.logb_self_eq_one (by norm_num),
    mul_one] at t
  refine t.trans_eq ?_
  push_cast
  ring

end QIso.FibreScale

