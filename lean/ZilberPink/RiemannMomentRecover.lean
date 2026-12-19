import ZilberPink.RiemannMomentArray

/-!
# Recovering the whole tuple from any simple coordinate root
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {v : Rows d n ℂ} {a : Param n m} {t : ℂ}

def Satisfies (a : Param n m) (t : ℂ) (x : Vec n) : Prop :=
  ∀ k, value a (k,none) t (x k) = 0 ∧ ∀ j,
    value a (k,some (some j)) t (x k) = x j * value a (k,some none) t (x k)

theorem Presents.root (h : Presents a t v) (k : Fin n) (w : ℂ) :
    value a (k,none) t w = 0 ↔ ∃ i, w = v i k := by
  simp only [h.2,form,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]

theorem skip_vanish (k : Fin n) {i j : Fin d} (h : i ≠ j) :
    skip v k (v j k) i = 0 := by
  unfold skip
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg h,sub_self])

theorem Presents.den (h : Presents a t v) (k i) :
    value a (k,some none) t (v i k) = skip v k (v i k) i := by
  rw [h.2]
  exact Finset.sum_eq_single i (fun _ _ h => skip_vanish _ h) (by simp)

theorem Presents.simple (h : Presents a t v) {k} (hk : Injective (fun i => v i k)) (i) :
    value a (k,some none) t (v i k) ≠ 0 := by
  rw [h.den]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  rename_i hn
  exact sub_ne_zero.mpr (hk.ne hn)

theorem Presents.satisfies (h : Presents a t v) (i) : Satisfies a t (v i) := by
  intro k
  refine ⟨(h.root k _).mpr ⟨i,rfl⟩,fun j => ?_⟩
  rw [h.den,h.2]
  unfold form
  refine Finset.sum_eq_single i ?_ (by simp)
  intro z _ hz
  rw [skip_vanish _ hz,mul_zero]

def recover (a : Param n m) (t : ℂ) (k : Fin n) (w : ℂ) : Vec n :=
  fun j => value a (k,some (some j)) t w / value a (k,some none) t w

theorem Satisfies.eq_recover {x : Vec n} (h : Satisfies a t x) {k} (hk : value a (k,some none) t (x k) ≠ 0) :
    x = recover a t k (x k) :=
  funext fun j => (eq_div_iff hk).mpr ((h k).2 j).symm

theorem Presents.satisfies_iff (h : Presents a t v) (x : Vec n) :
    Satisfies a t x ↔ ∃ i, v i = x := by
  refine ⟨fun hx => ?_,by rintro ⟨i,rfl⟩; exact h.satisfies i⟩
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨i,hi⟩ := (h.root _ _).mp (hx k).1
  refine ⟨i,?_⟩
  have hp := h.simple hk i
  have ha := hx.eq_recover (hi.symm ▸ hp)
  exact ((h.satisfies i).eq_recover hp).trans ((congrArg (recover a t k) hi.symm).trans ha.symm)

theorem Presents.recover_root (h : Presents a t v) {k : Fin n} {w : ℂ}
    (hw : value a (k,none) t w = 0) (hk : value a (k,some none) t w ≠ 0) :
    Satisfies a t (recover a t k w) ∧ recover a t k w k = w := by
  obtain ⟨i,rfl⟩ := (h.root _ _).mp hw
  rw [← (h.satisfies i).eq_recover hk]
  exact ⟨h.satisfies i,rfl⟩

end Moments

end
end ZilberPink.RiemannCover
