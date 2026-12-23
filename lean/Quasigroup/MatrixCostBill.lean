import Quasigroup.MatrixCostImage
import Quasigroup.MixedTheorem
import Quasigroup.MaskMeterWalk

/-! Separate the mixed charge n, the number of actual matrix requests and the sum of the counters returned by their matrix procedures. Only the first includes unspent reserves. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type r} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

structure Bill (n b : ℕ) where
  requests : ℕ
  work : ℕ
  fits : requests ≤ n
  limit : work ≤ b*requests

namespace Bill

def empty (n b : ℕ) : Bill n b := ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩

def unit (h : c ≤ b) : Bill 1 b := ⟨1,c,le_rfl,by simpa only [mul_one] using h⟩

def reserve (x : Bill n b) (h : n ≤ c) : Bill c b :=
  ⟨x.requests,x.work,x.fits.trans h,x.limit⟩

def widen (x : Bill n b) (h : b ≤ c) : Bill n c :=
  ⟨x.requests,x.work,x.fits,x.limit.trans (Nat.mul_le_mul_right _ h)⟩

def add {a : ℕ} (x : Bill n b) (y : Bill a b) : Bill (n+a) b :=
  ⟨x.requests+y.requests,x.work+y.work,Nat.add_le_add x.fits y.fits,
    by rw [mul_add]; exact Nat.add_le_add x.limit y.limit⟩

def sum {I : Type*} (L : List I) (f : I → ℕ) (g : ∀ i, Bill (f i) b) :
    Bill (L.map f).sum b := by
  induction L with
  | nil => exact empty 0 b
  | cons x L ih => exact (g x).add ih

theorem total (x : Bill n b) : x.work ≤ b*n := x.limit.trans (Nat.mul_le_mul_left _ x.fits)

end Bill

def Invoice (s : Program.{u,v,w,r} C D M N) (b : ℕ) :=
  ∀ (J : Type u) [Group J] [Finite J] [DistribMulAction J M] (x : Input J)
    (f : Maps J C D M) (P : Patch J M) (w : M), Bill (s J x f P w).calls b

end QIso.MatrixCost

