import Quasigroup.FullGroup

/-!
# Keeping formal sums apart from observed values

G consists of coefficient vectors on the alphabet. They add freely.
A word is observed only via view. Distinct vectors may have the same
observed value. Congruence is available only for short operands.
The definition imposes no homomorphism condition on view.
-/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law Prob

structure Window (G : Type*) [AddCommGroup G] where
  radius : ℕ
  size : G → ℕ
  view : G → G
  zero : size 0 = 0
  add : ∀ x y, size (x+y) ≤ size x + size y
  neg : ∀ x, size (-x) = size x
  scale : ∀ (n : ℕ) x, size (n • x) ≤ size x
  translate : ∀ x y a, size x ≤ radius → size y ≤ radius → size a ≤ radius →
    (view (x+a) = view (y+a) ↔ view x = view y)
  linear : ∀ (n : ℕ) x y, size x ≤ radius → size y ≤ radius →
    view x = view y → view (n • x) = view (n • y)

namespace Window
variable {G Ω Δ I : Type*} [AddCommGroup G] (W : Window G) {x y a b : G}

def Fits (X : Ω → G) (r : ℕ) : Prop := ∀ i, W.size (X i) ≤ r
def see (X : Ω → G) := W.view ∘ X

theorem sub (x y : G) : W.size (x-y) ≤ W.size x + W.size y := by
  simpa only [sub_eq_add_neg,W.neg] using W.add x (-y)

theorem merge (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius)
    (ha : W.size a ≤ W.radius) (hb : W.size b ≤ W.radius)
    (h : W.view x = W.view y) (k : W.view a = W.view b) :
    W.view (x+a) = W.view (y+b) := by
  refine ((W.translate x y a hx hy ha).mpr h).trans ?_
  rw [add_comm y a,add_comm y b]
  exact (W.translate a b y ha hb hy).mpr k

theorem remove (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius)
    (ha : W.size a ≤ W.radius) (hb : W.size b ≤ W.radius)
    (k : W.view a = W.view b) :
    W.view (x+a) = W.view (y+b) ↔ W.view x = W.view y := by
  rw [← W.merge hy hy ha hb rfl k,W.translate x y a hx hy ha]

theorem negate (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius) :
    W.view (-x) = W.view (-y) ↔ W.view x = W.view y := by
  have hx' := (W.neg x).le.trans hx
  have hy' := (W.neg y).le.trans hy
  constructor
  · intro e
    apply (W.remove hx hy hx' hy' e).mp
    simp
  · intro e
    apply (W.remove hx' hy' hx hy e).mp
    simp

theorem difference (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius)
    (ha : W.size a ≤ W.radius) (hb : W.size b ≤ W.radius)
    (h : W.view x = W.view y) (k : W.view a = W.view b) :
    W.view (x-a) = W.view (y-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact W.merge hx hy ((W.neg _).le.trans ha) ((W.neg _).le.trans hb) h
    ((W.negate ha hb).mpr k)

theorem size_sum (s : Finset I) (X : I → G) :
    W.size (∑ i ∈ s, X i) ≤ ∑ i ∈ s, W.size (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [W.zero]
  | insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (W.add _ _).trans (Nat.add_le_add_left ih _)

theorem uniform_sum (s : Finset I) (X : I → G) {r : ℕ} (h : ∀ i ∈ s, W.size (X i) ≤ r) :
    W.size (∑ i ∈ s, X i) ≤ s.card*r :=
  (W.size_sum s X).trans ((sum_le_sum h).trans_eq (by simp))

theorem sum_eq (s : Finset I) (X Y : I → G) {r : ℕ}
    (cap : s.card*r ≤ W.radius)
    (hx : ∀ i ∈ s, W.size (X i) ≤ r) (hy : ∀ i ∈ s, W.size (Y i) ≤ r)
    (e : ∀ i ∈ s, W.view (X i) = W.view (Y i)) :
    W.view (∑ i ∈ s, X i) = W.view (∑ i ∈ s, Y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul] at cap
    rw [sum_insert hi,sum_insert hi]
    have hx' : ∀ j ∈ s, W.size (X j) ≤ r := fun _ h => hx _ (mem_insert_of_mem h)
    have hy' : ∀ j ∈ s, W.size (Y j) ≤ r := fun _ h => hy _ (mem_insert_of_mem h)
    exact W.merge ((hx i (mem_insert_self _ _)).trans (by omega))
      ((hy i (mem_insert_self _ _)).trans (by omega))
      ((W.uniform_sum _ _ hx').trans (by omega)) ((W.uniform_sum _ _ hy').trans (by omega))
      (e _ (mem_insert_self _ _)) (ih (by omega) hx' hy' fun _ h => e _ (mem_insert_of_mem h))

variable [Fintype G] [Fintype Ω] [Fintype Δ]

def H (P : Prob G) := (P.map W.view).entropy

def Short (P : Prob G) (r : ℕ) : Prop := W.Fits P.val r

def gap (P Q : Prob G) := W.H (P+Q) - (W.H P + W.H Q)/2

def distance (P Q : Prob G) := W.H (P+Q.reflect) - (W.H P + W.H Q)/2

def mid (P Q : Prob G) := (W.H P + W.H Q)/2

theorem H_of (μ : Law Ω) (X : Ω → G) : W.H (ofVar μ X) = μ.ent (W.see X) := by
  rw [H,map_of,ent_of]
  rfl

theorem H_draw (P : Prob G) : W.H P = P.draw.ent (W.see P.val) := by
  simpa using W.H_of P.draw P.val

theorem fits_of (μ : Law Ω) (X : Ω → G) (r : ℕ) :
    W.Short (ofVar μ X) r ↔ W.Fits X r := by
  constructor
  · exact fun h a => h ⟨X a,μ.dist_pos X a⟩
  · intro h a
    have e : ∃ i, X i = a.val := by
      by_contra! none
      exact a.property.ne' (μ.dist_zero (fun i => (none i).symm))
    obtain ⟨i,hi⟩ := e
    change W.size a.val ≤ r
    exact hi ▸ h i

theorem short_add {P Q : Prob G} {r s : ℕ} (h : W.Short P r) (k : W.Short Q s) :
    W.Short (P+Q) (r+s) := by
  change W.Short (ofVar (P.draw.prod Q.draw) (plus P.val Q.val)) _
  rw [fits_of]
  exact fun i => (W.add _ _).trans (Nat.add_le_add (h i.1) (k i.2))

theorem short_zero : W.Short 0 0 := by
  let μ : Law Unit := ⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩
  rw [← zero_of μ,fits_of]
  exact fun _ => W.zero.le

theorem short_nsmul {P : Prob G} {r : ℕ} (h : W.Short P r) (n : ℕ) :
    W.Short (n • P) (n*r) := by
  induction n with
  | zero => simpa using W.short_zero
  | succ n ih => rw [succ_nsmul,Nat.succ_mul]; exact W.short_add ih h

theorem short_reflect {P : Prob G} {r : ℕ} (h : W.Short P r) :
    W.Short P.reflect r := by
  change W.Short (ofVar P.draw (-P.val)) _
  rw [fits_of]
  exact fun i => (W.neg _).le.trans (h i)

omit [Fintype G] in
theorem neg_ent (μ : Law Ω) {X : Ω → G} (h : W.Fits X W.radius) :
    μ.ent (W.see (-X)) = μ.ent (W.see X) :=
  μ.change fun x y => W.negate (h x) (h y)

theorem reflect_H {P : Prob G} {r : ℕ} (h : W.Short P r) (hr : r ≤ W.radius) :
    W.H P.reflect = W.H P := by
  change W.H (ofVar P.draw (-P.val)) = _
  rw [W.H_of,W.H_draw P]
  exact W.neg_ent P.draw fun i => (h i).trans hr

end Window
end QIso.Entropy
