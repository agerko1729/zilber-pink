import ZilberPink.MotionNormalizedSites

/-!
# Changing the independent variable in a logarithmic realization
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

namespace AffineSites

variable (e : AffineSites Q P)

def pull (A : ℂ → Mat r) (t : ℂ) : Mat r := e.a • A (e.coord t)

theorem coord_deriv (t : ℂ) : HasDerivAt e.coord e.a t := by
  simpa only [coord,mul_one] using ((hasDerivAt_id' t).const_mul e.a).add_const e.b

theorem pull_eq (f : ℂ → Mat r) (t : ℂ) (h : HasDerivAt f (A (e.coord t) * f (e.coord t)) (e.coord t)) :
    HasDerivAt (f ∘ e.coord) (e.pull A t * f (e.coord t)) t := by
  rw [pull,smul_mul_assoc]
  exact h.scomp_of_eq t (e.coord_deriv t) rfl

theorem pull_inverse (A : ℂ → Mat r) : e.symm.pull (e.pull A) = A := by
  funext t
  rw [pull,pull,e.right,show e.symm.a = e.a⁻¹ from rfl,inv_smul_smul₀ e.ne]

theorem pull_conjugate (σ : ArithmeticAut) (A : ℂ → Mat r) :
    conjugate σ (e.pull A) = (e.act σ).pull (conjugate σ A) := by
  funext t
  obtain ⟨z,rfl⟩ := σ.surjective t
  have he : (e.act σ).coord (σ z) = σ (e.coord z) := by
    change σ e.a * σ z + σ e.b = σ (e.a*z+e.b)
    rw [map_add,map_mul]
  rw [conjugate_apply,pull,pull,he,conjugate_apply]
  ext i j
  exact map_mul σ _ _

theorem analytic (h : AnalyticOnNhd ℂ A (punctured P)) : AnalyticOnNhd ℂ (e.pull A) (punctured Q) := by
  intro t ht
  have ha : AnalyticAt ℂ e.coord t := (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => e.a) t).smul ((h (e.coord t) ((e.mem _).not.mpr ht)).comp ha)

def realization (C : Realization V A) : Realization (V.pullback e.regular) (e.pull A) where
  C x := C.C (e.onModel x) ∘ e.coord
  det x := C.det (e.onModel x)
  equation x := e.pull_eq _ _ (C.equation (e.onModel x))
  overlap x := (e.regular.preimage_near (C.overlap (e.onModel x))).mono fun _ hy ht => hy ht

theorem poles_coord (t : ℂ) : poles P (e.coord t) = e.a^Q.card * poles Q t := by
  unfold poles
  rw [show (∏ p ∈ P, (e.coord t-p)) = ∏ p ∈ Q.image e.coord, (e.coord t-p) by rw [e.image],
    Finset.prod_image e.injective.injOn]
  have h (z : ℂ) : e.coord t - e.coord z = e.a * (t-z) := by unfold coord; ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const]

theorem fitted {d : Fin r → ℤ} (h : Fitted P A d) : Fitted Q (e.pull A) d := by
  intro i j
  obtain ⟨q,hq,hb⟩ := h i j
  let T := Polynomial.C e.a * Polynomial.X + Polynomial.C e.b
  let f := Polynomial.C (e.a * (e.a^Q.card)⁻¹) * q.comp T
  refine ⟨f,fun t ht => ?_,fun hf => ?_⟩
  · have he : T.eval t = e.coord t := by simp [T,coord]
    change f.eval t = poles Q t * (e.a * A (e.coord t) i j)
    rw [show f.eval t = (e.a * (e.a^Q.card)⁻¹) * q.eval (e.coord t) by
      simp only [f,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,he],
      hq (e.coord t) ((e.mem _).not.mpr ht),e.poles_coord]
    have hn := pow_ne_zero Q.card e.ne
    field_simp
  have hq' : q ≠ 0 := by rintro rfl; simp [f] at hf
  have hT : T.natDegree ≤ 1 := by unfold T; compute_degree!
  have hs : f.natDegree ≤ q.natDegree := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact Polynomial.natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left q.natDegree hT)
  exact (Int.ofNat_le.mpr hs).trans (e.card ▸ hb hq')

end AffineSites
end
end ZilberPink.ScottMotion
