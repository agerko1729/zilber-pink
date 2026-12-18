import ZilberPink.ComplexGerms
import ZilberPink.FlagCoeffBound
import ZilberPink.GenericDomain

/-!
# Integral local equations for the real orbit

One finite system works at every polarized frame of the orbit.
Its degree and size depend on the tensor format of the detector,
and the coefficient bound is linear in its entry bound. The
equations need not distinguish different real orbits globally.
-/

namespace ZilberPink.Coordinates

open Filter Tensor Set MvPolynomial
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {G : Set (Mat r)} {A B C : Mat r}

theorem Tensor.LineDetector.integral_real_orbit_equations (D : LineDetector G) (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) {H : ℝ} (hv : ∀ s, ‖D.v s‖ ≤ H) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ Fintype.card (Word r D.m D.k) ∧ (∀ p ∈ E, p.totalDegree ≤ D.k * (D.m * r)) ∧
      (∀ p ∈ E, CoeffBound p (tensorFactor r D.m D.k * H)) ∧
      ∀ C ∈ polarizedFrames w a Q, C ∈ orbitFrames a (realIdentityGroup G) B →
        ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a (realIdentityGroup G) B ↔
          ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0 := by
  classical
  choose v he using D.integral
  let S := Finset.univ.filter (fun s : Word r D.m D.k => weight w a s < 0)
  refine ⟨S.image (tensorNumerator v), Finset.card_image_le.trans (Finset.card_le_univ _), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    exact degree_tensorNumerator v s
  · intro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    exact tensorNumerator_bound (by simpa only [he] using hv) s
  · intro C hC hm
    have he' : (fun s => (v s : ℂ)) = D.v := funext he
    filter_upwards [D.eventually_real_orbit_iff_at hG hB hT hC hm,
      continuous_id.matrix_det.continuousAt.eventually_ne hC.1] with A hh hd
    change A.det ≠ 0 at hd
    rw [hh, filteredFrames, mem_setOf_eq, and_iff_right hd]
    simp only [Finset.forall_mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      eval_tensorNumerator _ _ hd, he', mul_eq_zero, or_iff_right (pow_ne_zero _ hd)]

theorem RationalGroup.zerosAt_real_orbit (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q)
    (hC : C ∈ polarizedFrames w a Q) : ComplexGerms.ZerosAt (orbitFrames a (realIdentityGroup G) B) C := by
  classical
  by_cases hc : C ∈ orbitFrames a (realIdentityGroup G) B
  · obtain ⟨D⟩ := exists_lineDetector hG
    obtain ⟨E, _, _, _, he⟩ := D.integral_real_orbit_equations hG hB hT (norm_le_pi_norm D.v)
    let f := fun (p : MvPolynomial (Fin r × Fin r) ℤ) (A : Mat r) =>
      eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p
    refine ⟨E.image f, ?_, ?_⟩
    · intro g hg
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hg
      simp only [f, eval₂_eq_eval_map]
      have hh (ij : Fin r × Fin r) : AnalyticAt ℂ (fun A : Mat r => A ij.1 ij.2) C :=
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ ij.1 ij.2)).analyticAt C
      exact AnalyticAt.aeval_mvPolynomial hh (p.map (Int.castRingHom ℂ))
    · simpa only [Finset.forall_mem_image] using he C hC hc
  · let K := genericDomain w a Q G B
    have he : Subtype.val '' K = orbitFrames a (realIdentityGroup G) B := by
      apply Subset.antisymm
      · rintro _ ⟨A, ha, rfl⟩
        exact ha
      · exact fun A ha => ⟨⟨A, real_orbit_subset_polarizedFrames hB hQ ha⟩, ha, rfl⟩
    have hn : C ∉ closure (orbitFrames a (realIdentityGroup G) B) := by
      intro hm
      have hk : (⟨C, hC⟩ : polarizedFrames w a Q) ∈ closure K := by
        rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image K, he]
        exact hm
      exact hc ((hG.isClosed_genericDomain hB hT).closure_subset hk)
    apply ComplexGerms.ZerosAt.empty.congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with A ha
    exact iff_of_false (notMem_empty A) (fun hm => ha (subset_closure hm))

end ZilberPink.Coordinates
