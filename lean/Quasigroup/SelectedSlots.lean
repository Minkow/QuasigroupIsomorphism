import Quasigroup.MinimizedBudget

/-! Extract the witnesses for the computed row lengths from the same
lists tested during minimization. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]
open PairedProjection Position Short
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
variable {X : Type w} [MulAction (ProductGroup K N) X]
    [DecidableEq X] [∀ i s, Fintype (Slot K N i s)] [∀ i s, DecidableEq (Slot K N i s)]
    (S : ∀ i, List (SpecialLinearGroup (N i) (K i))) (ys : ∀ i s, List (Slot K N i s))
    (x : X)

abbrev Domain := Shape K N (lengthAt K N S ys x)

def selected : Domain K N S ys x := fun i =>
  letI := MulAction.compHom X
    (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
  (first (S i) (ys i (lengthAt K N S ys x i)) x).getD 0

omit [Fintype I] [∀ i, Finite (K i)] in
theorem selected_good (i : I) (gen : groupOf (S i) = ⊤)
    (hit : seek K N S ys x i = some (lengthAt K N S ys x i)) :
    ∀ a : SpecialLinearGroup (N i) (K i), a • selected K N S ys x i = selected K N S ys x i →
      (Pi.mulSingle i a : ProductGroup K N) • x = x := by
  letI := MulAction.compHom X
    (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
  let m := lengthAt K N S ys x i
  have e0 := List.find?_some
    (show scan (S i) (ys i) x (Fintype.card (N i)) = some m from hit)
  have successAt : (first (S i) (ys i m) x).isSome := e0
  obtain ⟨z,e⟩ := Option.isSome_iff_exists.mp successAt
  have eq : selected K N S ys x i = z := by
    change (first (S i) (ys i m) x).getD 0 = z
    rw [e]
    rfl
  intro a ha
  rw [eq] at ha
  exact choice_ok (S i) e a (by rw [gen]; exact Subgroup.mem_top _) ha

variable [Finite X] (b : I → ℝ)
   (gen : ∀ i, groupOf (S i) = ⊤) (full : ∀ i s y, y ∈ ys i s)
   (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
   (idx : ∀ i, Real.logb (Nat.card (K i)) (Nat.card X) ≤ b i*Fintype.card (N i))
include gen full nonneg large idx

theorem combined (g : ProductGroup K N) (h : g • selected K N S ys x = selected K N S ys x) :
    g • x = x := by
  have good := (budget K N S ys x b gen full nonneg large idx).1
  exact Subgroup.pi_mem_of_mulSingle_mem (H := MulAction.stabilizer _ x) g
    (fun i => selected_good K N S ys x i (gen i) (good i) _ (congrFun h i))

end QIso.SmallIndex
