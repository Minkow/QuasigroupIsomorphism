import Quasigroup.VectorModelFast
import Quasigroup.TranslationRoute

/-! A route retains an explicit order and a certified comparison routine on its last board. A forward match is inherited. The reverse map requires the entire answer at the endpoint. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier
variable {e t i j : ℕ} {A : Stage G}

structure Frame (A : Stage G) (N : Subgroup G) (e t : ℕ) where
  route : Board.Route A.board N e t
  order : Deck route.last.X
  test : (route.last.X → ℕ) → G → Bool
  good : test = (Stage.mk route.last order).equal
  forward : ∀ g, A.board.Match g → route.last.Match g

namespace Frame

def last (h : Frame A N e t) : Stage G := ⟨h.route.last,h.order⟩

def terminal (A : Stage G) (h : A.board.Fixed N)
    (test : (A.board.X → ℕ) → G → Bool) (good : test = A.equal) : Frame A N e 0 :=
  ⟨Board.Route.done h,A.order,test,good,fun _ t => t⟩

def link (p : Board.Pass A.board N e) (B : Deck p.next.X) (f : (p.next.X → ℕ) → G → Bool)
    (h : f = (Stage.mk p.next B).equal) (m : ∀ g, A.board.Match g → p.next.Match g) :
    Frame A N e 1 :=
  ⟨⟨p.next,p.fixed,by simpa only [pow_one] using p.next_size,p.need,p.slow,p.restore⟩,
    B,f,h,m⟩

def join (l : Frame A H e i) (r : Frame l.last N e j) : Frame A N e (j+i) where
  route := {
    last := r.route.last
    fixed := r.route.fixed
    size := by
      rw [Nat.add_comm j i,pow_add,pow_mul]
      exact r.route.size.trans (Nat.pow_le_pow_left l.route.size _)
    need := l.route.need × r.route.need
    slow := (l.route.slow,r.route.slow)
    restore u w := l.route.restore u.1 (r.route.restore u.2 w)
  }
  order := r.order
  test := r.test
  good := r.good
  forward g a := r.forward g (l.forward g a)

end Frame

end QIso.VectorChain

