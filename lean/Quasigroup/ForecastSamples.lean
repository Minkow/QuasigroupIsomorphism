import Quasigroup.ForecastProposals

/-! Temporary names have two shapes. Both are two ordered lists of group elements, with the observations defined on the original relations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
variable {W x c b : ℕ}
open Energy
variable {A : Type s} {B : Type t} {X : Type u} {Y : Type v}
  {J : Type w} (H : Finset J)

inductive Form
  | box | grid
deriving DecidableEq, Fintype

def firstLen (d : ℕ) : Form → ℕ
  | .box => Cluster.Paper.rows d
  | .grid => side d

def secondLen (T d : ℕ) : Form → ℕ
  | .box => width T
  | .grid => side d

abbrev Labels (T d : ℕ) (q : Form) (A : Type s) :=
  (Fin (firstLen d q) → A) × (Fin (secondLen T d q) → A)

def price (T d : ℕ) (q : Form) := 1+T*(firstLen d q + secondLen T d q)

theorem grid_price : price T d .grid = panelNames T (side d) := by
  simp only [price,firstLen,secondLen,panelNames]
  ring

theorem label_price (h : Valid T d η) (w : W ≤ T) (q : Form) :
    (price T d q+1)*W^10 ≤ d := by
  cases q
  · exact (names_allowed h w).1
  rw [grid_price]
  exact (names_allowed h w).2

theorem label_pos (q : Form) : 1 ≤ price T d q :=
  Nat.le_add_right _ _

def widen (B : Type t) [Fintype B] (T d : ℕ) (q : Form) :=
  H ×ˢ (univ : Finset (Labels T d q B))

theorem widened [Fintype B] (q : Form) (h : H.card ≤ 2^d)
    (size : Fintype.card B ≤ 2^(d*T)) :
    (widen H B T d q).card ≤ 2^(d*price T d q) := by
  rw [widen,card_product,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,← pow_add]
  refine (Nat.mul_le_mul h (Nat.pow_le_pow_left size _)).trans_eq ?_
  rw [← pow_mul,← pow_add,price]
  congr 1
  ring

variable [AddCommGroup A] [AddCommGroup B]
  (p : ℕ) [Fact p.Prime] (R : A → Finset X) (D : B → Finset Y)

def readout (T d : ℕ) : (q : Form) → Labels T d q A → Finset X
  | .box, u => Cluster.observed R p u.1 u.2
  | .grid, u => Cluster.panel R u

def rename (E : A ≃+ B) {q : Form} (x : Labels T d q A) :
    Labels T d q B := (E ∘ x.1,E ∘ x.2)

theorem moved [AddCommGroup X] [AddCommGroup Y] (E : A ≃+ B) (G : X ≃+ Y)
    (rel : ∀ x y, y ∈ R x ↔ G y ∈ D (E x)) (q : Form) (x : Labels T d q A) :
    carries G.toEquiv (readout p R T d q x) (readout p D T d q (rename E x)) := by
  cases q
  · exact Cluster.seen E G rel p x.1 x.2
  exact Cluster.cells E G rel x

end QIso.Forecast

