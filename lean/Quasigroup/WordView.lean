import Quasigroup.ShortWords

/-!
# Local observation of coefficient vectors

On all words under the bound the observed equality is exactly the
original one. A translation at radius ⌊s/2⌋ uses at most s letters on
either side. Scalar congruence follows by repeated addition of reduced
words and never asks for a long concatenation.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy
variable {A : Type*} {s p : ℕ}

def Rules.value (R : Rules A s) (w : Multiset A) :=
  {v | v.card ≤ s ∧ R.same w v}

theorem Rules.equal (R : Rules A s) {x y : Multiset A} (hx : x.card ≤ s) (hy : y.card ≤ s) :
    R.value x = R.value y ↔ R.same x y := by
  constructor
  · intro h
    have h' : y ∈ R.value x := h.symm ▸ (show y ∈ R.value y from ⟨hy,R.refl _ hy⟩)
    exact h'.2
  · intro he
    ext z
    exact ⟨fun ⟨hz,h⟩ => ⟨hz,R.trans hy hx hz (R.symm hx hy he) h⟩,
      fun ⟨hz,h⟩ => ⟨hz,R.trans hx hy hz he h⟩⟩

variable {R : Rules A s} [Fintype A]
namespace Alphabet
variable (F : Alphabet R p) {x y z w : Form A p}

def observation := R.value ∘ F.encode
def read (x : Form A p) := Function.invFun F.observation (F.observation x)

theorem value_read (x : Form A p) :
    F.observation (F.read x) = F.observation x := Function.invFun_eq ⟨x,rfl⟩

theorem eq_read : F.read x = F.read y ↔ F.observation x = F.observation y := by
  constructor
  · intro he
    rw [← F.value_read x,he,F.value_read]
  · exact fun e => congrArg (Function.invFun F.observation) e

theorem same_read (hx : (F.encode x).card ≤ s) (hy : (F.encode y).card ≤ s) :
    F.read x = F.read y ↔ R.same (F.encode x) (F.encode y) :=
  F.eq_read.trans (R.equal hx hy)

def weight (x : Form A p) := (F.encode x).card

theorem plus (x y : Form A p) : F.weight (x+y) ≤ F.weight x + F.weight y :=
  F.len_add _ x y

theorem comparison (hx : F.weight x + F.weight z ≤ s) (hy : F.weight y + F.weight w ≤ s) :
    F.read (x+z) = F.read (y+w) ↔
      R.same (F.encode x+F.encode z) (F.encode y+F.encode w) := by
  have h₁ : (F.encode (x+z)).card ≤ s := (F.plus _ _).trans hx
  have h₂ : (F.encode (y+w)).card ≤ s := (F.plus _ _).trans hy
  have h₃ : (F.encode x+F.encode z).card ≤ s := by rw [Multiset.card_add]; exact hx
  have h₄ : (F.encode y+F.encode w).card ≤ s := by rw [Multiset.card_add]; exact hy
  rw [eq_read,observation,Function.comp_apply,Function.comp_apply,
    (R.equal h₁ h₃).mpr (F.combine x z hx),(R.equal h₂ h₄).mpr (F.combine y w hy)]
  exact R.equal h₃ h₄

theorem translated (hx : F.weight x ≤ s/2) (hy : F.weight y ≤ s/2) (hz : F.weight z ≤ s/2) :
    F.read (x+z) = F.read (y+z) ↔ F.read x = F.read y := by
  have hl : F.weight x + F.weight z ≤ s := by omega
  have hr : F.weight y + F.weight z ≤ s := by omega
  rw [F.comparison hl hr,F.same_read (hx.trans (Nat.div_le_self _ _)) (hy.trans (Nat.div_le_self _ _))]
  exact ⟨R.cancel hl hr,fun h => R.add hl hr h (R.refl _ (hz.trans (Nat.div_le_self _ _)))⟩

theorem merge (hx : F.weight x ≤ s/2) (hy : F.weight y ≤ s/2)
    (hz : F.weight z ≤ s/2) (hw : F.weight w ≤ s/2)
    (e : F.read x = F.read y) (f : F.read z = F.read w) :
    F.read (x+z) = F.read (y+w) := by
  rw [(F.translated hx hy hz).mpr e,add_comm y,add_comm y]
  exact (F.translated hz hw hy).mpr f

theorem scaling (hx : F.weight x ≤ s/2) (hy : F.weight y ≤ s/2)
    (e : F.read x = F.read y) (n : ℕ) : F.read (n • x) = F.read (n • y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    exact F.merge ((F.len_scale _ _ _).trans hx) ((F.len_scale _ _ _).trans hy) hx hy ih e

def window : Window (Form A p) where
  radius := s/2
  size := F.weight
  view := F.read
  zero := by simp [weight,F.encode_zero]
  add := F.plus
  neg := F.len_neg _
  scale := F.len_scale _
  translate := fun _ _ _ => F.translated
  linear := fun n _ _ hx hy e => F.scaling hx hy e n

variable [Fact p.Prime]

theorem weight_unit (a : A) : F.weight (unit p a) = 1 := by simp [weight,F.encode_unit]

theorem neg (hs : 1 ≤ s) (a : A) :
    ∃ b, F.window.view (unit p b) = F.window.view (-unit p a) := by
  refine ⟨F.mul (-1) a,?_⟩
  have he : -unit p a = Pi.single a (-1) := by
    funext i
    by_cases hi : i = a <;> simp [unit,Pi.single_apply,hi]
  have ht : F.weight (-unit p a) = 1 :=
    (F.len_neg _ _).trans (F.weight_unit _)
  apply (F.same_read (show F.weight (unit p _) ≤ s from (F.weight_unit _).le.trans hs)
    (ht.le.trans hs)).mpr
  rw [F.encode_unit,he]
  exact F.scaled_letter _ _ hs

theorem twice (hs : 2 ≤ s) (a : A) :
    ∃ b, F.window.view (unit p b) = F.window.view (unit p a + unit p a) := by
  refine ⟨F.mul (1+1) a,?_⟩
  have he : unit p a + unit p a = Pi.single a (1+1) := by
    funext i
    by_cases hi : i = a <;> simp [unit,Pi.single_apply,hi]
  have ht : F.weight (unit p a + unit p a) ≤ s :=
    (F.plus _ _).trans (by rw [F.weight_unit]; omega)
  apply (F.same_read (show F.weight (unit p _) ≤ s from (F.weight_unit _).le.trans (by omega)) ht).mpr
  rw [F.encode_unit,he]
  exact F.scaled_letter _ _ (by omega)

theorem letters (hs : 2 ≤ s) : F.window.Letters (unit p) := by
  refine ⟨fun a => (F.weight_unit a).le,?_,F.twice hs⟩
  intro a b he
  have h (i : A) : (F.encode (unit p i)).card ≤ s := (F.weight_unit _).le.trans (by omega)
  have e := (F.same_read (h a) (h b)).mp he
  rw [F.encode_unit,F.encode_unit] at e
  exact F.distinct _ _ e

theorem faithful {u v : Multiset A} (hu : u.card ≤ s) (hv : v.card ≤ s) :
    F.window.view (form u) = F.window.view (form v) ↔ R.same u v := by
  have h (a : Multiset A) (ha : a.card ≤ s) :
      F.observation (form a) = R.value a :=
    (R.equal ((F.length_form _).trans ha) ha).mpr (F.representation _ ha)
  change F.read _ = F.read _ ↔ _
  rw [F.eq_read,h u hu,h v hv,R.equal hu hv]

end Alphabet
end QIso.Words
