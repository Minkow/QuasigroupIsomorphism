import Quasigroup.PlaneOrbit
import Quasigroup.PlaneIndependent

/-! Two nonconstant pairs force quadratically many distinct weights.
Intertwining injections suffice. They need not form a group action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

def Relabel (a : D → End M) (r : K → End M) : Prop :=
  ∀ σ : Equiv.Perm D, ∃ s : End M, Function.Injective s ∧
    (∀ i, a i*s = s*a (σ i)) ∧ ∀ k, Commute (r k) s

theorem Relabel.live (h : Relabel a r) {c : D → K} (e : At a r c v) (nz : v ≠ 0)
    (σ : Equiv.Perm D) : ∃ w, At a r (c ∘ σ) w ∧ w ≠ 0 := by
  obtain ⟨s,inj,t,u⟩ := h σ
  refine ⟨s v,fun i => ?_,fun z => nz (inj (z.trans (map_zero _).symm))⟩
  change (a i*s) v = (r (c (σ i))*s) v
  rw [t,(u _).eq]
  exact congrArg s (e _)

variable {A : PairIndex I → End M}

def varies (A : PairIndex I → End M) (i : I) (x : M) := A (false,i) x ≠ A (true,i) x

theorem quadratic [Fintype I] [Finite M] (h : Spectrum A r) (relabel : Relabel A r)
    {p d : ℕ} (prime : Nat.Prime p) (size : Nat.card M = p^d)
    {i j : I} (ne : i ≠ j) (x : varies A i v) (y : varies A j v)
    {c : PairIndex I → K} (e : At A r c v) : p^(Fintype.card I ^ 2) ≤ Nat.card M := by
  have nz : v ≠ 0 := fun t => x (by simp [t])
  have u (k : I) (m : varies A k v) : c (false,k) ≠ c (true,k) := by
    intro t
    apply m
    rw [e,e,t]
  obtain ⟨P,inj⟩ := orbit c ne (u i x) (u j y)
  simpa only [Fintype.card_prod,pow_two] using
    h.size inj prime size (fun l => relabel.live e nz (P l))

def separate (a b : End M) := ∀ x, a ((a-b) x) = b ((a-b) x) → (a-b) x = 0

theorem mixed_zero [Fintype I] [Finite M] (h : Spectrum A r) (relabel : Relabel A r)
    {p d : ℕ} (prime : Nat.Prime p) (size : Nat.card M = p^d)
    (small : Nat.card M < p^(Fintype.card I ^ 2))
    (pure : ∀ i, separate (A (false,i)) (A (true,i))) {i j : I} (ne : i ≠ j) :
    (A (false,i)-A (true,i)) * (A (false,j)-A (true,j)) = 0 := by
  let f := fun i => A (false,i) - A (true,i)
  have commute (i j) : Commute (f i) (f j) :=
    ((h.axes _ _).sub_right (h.axes _ _)).sub_left ((h.axes _ _).sub_right (h.axes _ _))
  let P := fun v => (∃ x, v = f i x) ∧ (∃ x, v = f j x)
  have st (a k x) (m : P x) : P ((A a-r k) x) := by
    have q (b) (e : ∃ y, x = f b y) : ∃ y, (A a-r k) x = f b y := by
      obtain ⟨y,rfl⟩ := e
      have u : Commute (A a-r k) (f b) :=
        ((h.axes _ _).sub_right (h.axes _ _)).sub_left
          ((h.mixed _ _).symm.sub_right (h.mixed _ _).symm)
      exact ⟨_,congrArg (fun g : End M => g y) u.eq⟩
    exact ⟨q i m.1,q j m.2⟩
  apply AddMonoidHom.ext
  intro x
  change (f i*f j) x = 0
  by_contra nz
  have a : P ((f i*f j) x) := ⟨⟨f j x,rfl⟩,⟨f i x,congrArg (fun g : End M => g x) (commute i j).eq⟩⟩
  obtain ⟨v,m,t,c,e⟩ := h.witness st a nz
  have q (k) (p : ∃ x, v = f k x) : varies A k v := by
    obtain ⟨y,rfl⟩ := p
    exact fun e => t (pure k y e)
  exact small.not_ge (quadratic h relabel prime size ne (q i m.1) (q j m.2) e)

end QIso.Planes
