import Quasigroup.FibreArcStep

/-! A pinned value forces at most one surviving value at each position in its component. The support test checks every pair, including the two ends of any unused edge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArc
open Consistency Finset Relation
universe u v
variable {I : Type u} {K : I → Type v} {R : Pairs K}
set_option maxHeartbeats 1200000
variable [Fintype I] [∀ i, Fintype (K i)]
def lock (S : Domain K) (i : I) (a : K i) : Domain K :=
  S.filter fun z => z.1 = i → z = ⟨i,a⟩

variable {T : Test K} {S : Domain K} {i : I} {a : K i}
def trial (T : Test K) (S : Domain K) (i : I) (a : K i) := prune T (lock S i a)
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem lock_le (S : Domain K) (i : I) (a : K i) : lock S i a ⊆ S := filter_subset _ _
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem chosen {b : K i} (h : Sigma.mk i b ∈ lock S i a) : b = a :=
  sigma_mk_injective ((mem_filter.mp h).2 rfl)
omit [Fintype I] [∀ i, Fintype (K i)] in
theorem locked {f : ∀ j, K j} (w : Within S f) (e : f i = a) : Within (lock S i a) f := by
  intro j
  refine mem_filter.mpr ⟨w j,?_⟩
  change j = i → Sigma.mk j (f j) = Sigma.mk i a
  rintro rfl
  rw [e]

variable (t : Sound T R) (N : Network R)
include t
theorem unique {j : I} (e : N.part i = N.part j) :
    ∀ b c : K j, Sigma.mk j b ∈ trial T S i a → Sigma.mk j c ∈ trial T S i a → b = c := by
  have path : ReflTransGen N.edge i j := Quotient.exact e
  clear e
  induction path with
  | refl =>
    intro b c hb hc
    exact (chosen (sub _ _ hb)).trans (chosen (sub _ _ hc)).symm
  | @tail j k _ edge ih =>
    intro b c hb hc
    obtain ⟨x,hx,xr⟩ := support t hb j
    obtain ⟨y,hy,yr⟩ := support t hc j
    obtain rfl := ih _ _ hx hy
    exact N.determined j k edge x b c xr yr

theorem paired {j k : I} {b : K j} {c : K k} (e : N.part i = N.part j)
    (hb : Sigma.mk j b ∈ trial T S i a) (hc : Sigma.mk k c ∈ trial T S i a) :
    R j k b c := by
  obtain ⟨x,hx,xr⟩ := support t hc j
  rwa [unique t N e _ _ hx hb] at xr

omit t [Fintype I] [∀ i, Fintype (K i)] in
theorem apart {j k : I} (e : N.part j ≠ N.part k) (b : K j) (c : K k) : R j k b c :=
  N.free j k (fun h => e (congrArg N.part h))
    (fun h => e (Quotient.sound (show ReflTransGen N.edge j k from .single h))) b c

end QIso.FibreArc

