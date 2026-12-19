import ZilberPink.DiskHeightCover
import ZilberPink.FineGaussian
import ZilberPink.ComplexRational

/-!
# Moving independent tuples by arbitrary translations over the coefficient field
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

theorem translate_independent (x : Vec n) (hx : Function.Injective (aeval x : MvPolynomial (Fin n) E →ₐ[E] ℂ))
    (c : Fin n → E) : ∃ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) ∧ ∀ i, σ (x i) = x i + c i := by
  let A := MvPolynomial (Fin n) E
  let f : A →ₐ[E] A := aeval (fun i => X i + C (c i))
  let g : A →ₐ[E] A := aeval (fun i => X i - C (c i))
  have hg : g.comp f = AlgHom.id E A := by ext i : 1; simp [f,g,A]
  have hf : f.comp g = AlgHom.id E A := by ext i : 1; simp [f,g,A]
  let e := (AlgEquiv.ofAlgHom f g hf hg).toRingEquiv
  let K := FractionRing A
  let h := (aeval x : A →ₐ[E] ℂ).toRingHom
  letI : Algebra K ℂ := (IsFractionRing.lift (K:=K) (g:=h) hx).toAlgebra
  let τ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
  obtain ⟨σ,hσ⟩ := extend_to_complex τ
  have he (p : A) : σ (h p) = h (f p) := by
    have hh := hσ (algebraMap A K p)
    have hm (p : A) : algebraMap K ℂ (algebraMap A K p) = h p := IsFractionRing.lift_algebraMap _ _
    rw [show τ (algebraMap A K p) = algebraMap A K (f p) from IsFractionRing.ringEquivOfRingEquiv_algebraMap e p,
      hm,hm] at hh
    exact hh
  refine ⟨σ,fun a => ?_,fun i => ?_⟩
  · simpa [f,h,A] using he (C a)
  simpa [f,h,A] using he (X i)

theorem gaussian_near (hE : Gaussian.field ≤ E) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ c : E, ‖z - (c:ℂ)‖ < r := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  obtain ⟨m,hm,hz⟩ := ((h.eventually (Filter.eventually_gt_atTop (2/r))).and
    (h.eventually (Filter.eventually_ge_atTop (‖z‖+1)))).exists
  obtain ⟨c,hc,-⟩ := Gaussian.approx_clear m z hz
  refine ⟨⟨c,hE c.property⟩,?_⟩
  change ‖z - (c:ℂ)‖ < r
  rw [hc]
  exact (Gaussian.approx_error m z).trans_lt ((div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hr).mp hm))

theorem move_independent (hE : Gaussian.field ≤ E) (x : Vec n)
    (hx : Function.Injective (aeval x : MvPolynomial (Fin n) E →ₐ[E] ℂ)) {U : Set (Vec n)}
    (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) ∧ σ ∘ x ∈ U := by
  obtain ⟨y,hy⟩ := hu
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho y hy
  choose c hc using fun i => gaussian_near E hE (y i - x i) hr
  obtain ⟨σ,hσ,he⟩ := translate_independent E x hx c
  refine ⟨σ,hσ,hb ((dist_pi_lt_iff hr).mpr fun i => ?_)⟩
  rw [Function.comp_apply,he,dist_comm,dist_eq_norm,← sub_sub]
  exact hc i

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine
