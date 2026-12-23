import Quasigroup.CorrectScan
import Quasigroup.CorrectNatural

/-! A total executable decoder. The same output is proved for the concrete search and the mathematical voting rule, including an abstention. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

variable {X : Type u} [AddCommGroup X] [Fintype X] [Module (ZMod n) X]
  {Z : Type w} [DecidableEq Z] {F P : X → Z} {z : Z}

omit [DecidableEq Z] in
theorem singleton_cert (S : Finset Z) (h : S.card = 1) : ∃! z, z ∈ S ∧ True := by
  obtain ⟨y,rfl⟩ := card_eq_one.mp h
  exact ⟨y,⟨mem_singleton_self _,trivial⟩,fun _ u => mem_singleton.mp u.1⟩

def extract (S : Finset Z) (fallback : Z) : Z :=
  if h : S.card = 1 then S.choose (fun _ => True) (singleton_cert S h) else fallback

omit [DecidableEq Z] in
theorem one_color (x y : Z) : extract {x} y = x := by
  rw [extract,dif_pos (card_singleton x)]
  exact mem_singleton.mp (choose_mem _ _ _)

def decode (n r k : ℕ) [NeZero n] [Module (ZMod n) X] (F : X → Z) (x : X) :=
  extract (output n r k F x) (F x)

variable (sq : Squarefree n) (u : Long n r k)
include sq u

theorem computes (F : X → Z) : decode n r k F = recover n r k F := by
  funext x
  by_cases h : ∃ z, Wins n r k F x z
  · have t : output n r k F x = {h.choose} := by
      ext z
      rw [output_iff sq u,mem_singleton]
      exact ⟨fun a => sole sq u a h.choose_spec,fun a => a.symm ▸ h.choose_spec⟩
    rw [decode,t,one_color,recover,dif_pos h]
  have t : output n r k F x = ∅ := by
    ext z
    rw [output_iff sq u]
    exact iff_of_false (fun a => h ⟨z,a⟩) (notMem_empty _)
  rw [decode,t,recover,dif_neg h]
  simp [extract]

theorem decode_exact (h : Rep n k P) (s : 2 * ((n:ℝ)^r * error F P) < 1) :
    decode n r k F = P := (computes sq u F).trans (result sq u h s)

theorem decode_natural {Y : Type v} [AddCommGroup Y] [Fintype Y] [Module (ZMod n) Y]
    {G : Y → Z} (e : X ≃+ Y) (same : ∀ x, G (e x) = F x) (x : X) :
    decode n r k G (e x) = decode n r k F x := by
  rw [computes sq u,computes sq u,natural e same]

end QIso.Correct

