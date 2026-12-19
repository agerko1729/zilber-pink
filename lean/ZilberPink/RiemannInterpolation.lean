import ZilberPink.RiemannMomentRecover

/-!
# Pointwise interpolation without a global separating coordinate
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
open Coordinates Moments
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P} (S : Sheets π)
variable {n : ℕ} {u : Ω → Vec n} (hi : Injective u)

include S hi in
theorem separate_at (x : Ω) :
    ∃ p : PrimeChart.Pol n, MvPolynomial.eval (u x) p ≠ 0 ∧
      ∀ y, π y = π x → y ≠ x → MvPolynomial.eval (u y) p = 0 := by
  classical
  let I := ↥((S.fiber (π x)).erase x)
  have h (i : I) : ∃ k, u x k ≠ u i.val k := by
    by_contra! he
    exact (Finset.mem_erase.mp i.property).1 (hi (funext he)).symm
  choose k hk using h
  let p : PrimeChart.Pol n := ∏ i : I, (MvPolynomial.X (k i) - MvPolynomial.C (u i.val (k i)))
  have hp (y) : MvPolynomial.eval (u y) p = ∏ i, (u y (k i)-u i.val (k i)) := by simp [p]
  refine ⟨p,?_,fun y hy hn => ?_⟩
  · rw [hp]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hk i))
  let i : I := ⟨y,Finset.mem_erase.mpr ⟨hn,(S.mem_fiber _ _).mpr hy⟩⟩
  rw [hp]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

variable [T2Space Ω]

theorem interpolation_pair {f g : Ω → ℂ} (hf : S.Controlled f) (hg : S.Controlled g) (x : Ω)
    (h : ∀ y, π y = π x → y ≠ x → g y ≠ g x) :
    ∃ p q : Moments.Poly, q.eval₂ (Polynomial.evalRingHom (π x).val) (g x) ≠ 0 ∧
      ∀ y, p.eval₂ (Polynomial.evalRingHom (π y).val) (g y) =
        f y * q.eval₂ (Polynomial.evalRingHom (π y).val) (g y) := by
  let v := fun y => ![g y,f y]
  have hv (i) : S.Controlled (fun y => v y i) := by fin_cases i <;> assumption
  choose p hp using exists_moment S hv
  have he (b : Entry 2) (t) (i) :
      (p b).eval₂ (Polynomial.evalRingHom t.val) (g (S.list t i)) =
        form (v ∘ S.list t) b (g (S.list t i)) := by rw [← Polynomial.eval_map,hp,eval_table]
  let q := p (0,some none)
  have hq (t) (i) : q.eval₂ (Polynomial.evalRingHom t.val) (g (S.list t i)) =
      skip (v ∘ S.list t) 0 (g (S.list t i)) i := by
    rw [show q = p (0,some none) from rfl,he]
    exact Finset.sum_eq_single i (fun _ _ hi => skip_vanish _ hi) (by simp)
  refine ⟨p (0,some (some 1)),q,?_,fun y => ?_⟩
  · obtain ⟨i,hi⟩ := S.list_surj (rfl : π x = π x)
    have heq := hq (π x) i
    rw [hi] at heq
    rw [heq]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    split
    · exact one_ne_zero
    rename_i hn
    have hn' : S.list (π x) j ≠ x := fun ht => hn (S.list_inj _ (hi.trans ht.symm))
    exact sub_ne_zero.mpr (h _ (S.list_proj _ j) hn').symm
  obtain ⟨i,hi⟩ := S.list_surj (rfl : π y = π y)
  have hnum := he (0,some (some 1)) (π y) i
  have hden := hq (π y) i
  rw [hi] at hnum hden
  rw [hnum,hden]
  change (∑ j, f (S.list (π y) j) * skip (v ∘ S.list (π y)) 0 (g y) j) =
    f y * skip (v ∘ S.list (π y)) 0 (g y) i
  rw [Finset.sum_eq_single i]
  · rw [hi]
  · intro j _ hn
    have hs := skip_vanish (v := v ∘ S.list (π y)) 0 hn
    change skip _ _ (g (S.list _ i)) _ = _ at hs
    rw [hi] at hs
    rw [hs,mul_zero]
  simp

end Sheets

end
end ZilberPink.RiemannCover
