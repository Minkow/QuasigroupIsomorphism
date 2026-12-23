import Quasigroup.HyperbolicRank
import Quasigroup.SignedEmbed

/-! Identify the mixed roots with linear shears, including the elementary generators used in the earlier linear support theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {r t : I → K}

theorem tracks (h : Flat s (high r) (low t)) : Signed.Tracks (slide h.perp) h.aut := by
  have fst (z : V I K) : (h.aut z).1 = block s r t *ᵥ z.1 := by
    rw [h.eval,move,low_right,block_vec]
    simp only [high,low,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero]
  refine ⟨fst,fun x => Prod.ext (fst _) ?_⟩
  change (h.aut (high x)).2 = 0
  rw [h.eval,move,high_high,map_zero,zero_smul]
  simp [high]

theorem elementary (s : Shape K) {i j : I} (e : i ≠ j) (c : K) :
    Flat s (high (Pi.single i (-c))) (low (Pi.single j 1)) := by
  refine ⟨null_high _ _,null_low _ _,?_⟩
  rw [high_left,single_dotProduct]
  change -c * s.σ ((Pi.single j 1 : I → K) i) = 0
  rw [Pi.single_eq_of_ne e,map_zero,mul_zero]

theorem elementary_eq (s : Shape K) {i j : I} (e : i ≠ j) (c : K) :
    slide (elementary s e c).perp = BlockTest.move K e c := by
  apply Subtype.ext
  change block s _ _ = transvection i j c
  ext a b
  rw [entry,transvection,Matrix.add_apply]
  congr 1
  by_cases h : a = i
  · subst a
    by_cases k : b = j
    · subst b
      simp [bar]
    simp [bar,k,single,Ne.symm k]
  simp [bar,h,single,Ne.symm h]

theorem liftable (s : Shape K) (L : SpecialLinearGroup I K) :
    ∃ g ∈ group s ([] : List (V I K)), Signed.Tracks L g := by
  have e : Signed.liftable (group s ([] : List (V I K))) I K = ⊤ := by
    apply BlockTest.generated
    intro i j t c
    rw [←elementary_eq s t c]
    have u := elementary s t c
    exact ⟨u.aut,u.mem (by simp [Free]) (by simp [Free]),tracks u⟩
  exact show L ∈ Signed.liftable (group s ([] : List (V I K))) I K by rw [e]; trivial

end QIso.Hyperbolic

