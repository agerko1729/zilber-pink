import Mathlib.Algebra.MvPolynomial.Monad
import ZilberPink.MTQuotient
import ZilberPink.ComplexRational
import ZilberPink.DirectionalSubspace

/-!
# Point groups under a rational Hodge quotient

On the subgroup preserving the kernel, the induced endomorphism
is a homomorphism. Pulling back rational equations gives the
point group inclusion. Differentiation gives the Lie inclusion.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Set Filter
open scoped Topology

variable {r s : ℕ} (P : MTQuotient r s) {A : Mat r}

theorem l_map (σ : ℂ ≃+* ℂ) (A : Mat r) : P.l (A.map σ) = (P.l A).map σ := by
  simp only [l_apply, Matrix.map_mul, P.rational_q, P.rational_section]

theorem l_mul_inv (hA : P.Respects A) (hd : A.det ≠ 0) : P.l A * P.l A⁻¹ = 1 := by
  rw [← P.l_mul hA, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), P.l_one]

theorem l_det_ne (hA : P.Respects A) (hd : A.det ≠ 0) : (P.l A).det ≠ 0 := by
  intro he
  have h := congrArg Matrix.det (P.l_mul_inv hA hd)
  simp only [Matrix.det_mul, Matrix.det_one, he, zero_mul, zero_ne_one] at h

theorem l_inv (hA : P.Respects A) (hd : A.det ≠ 0) : P.l A⁻¹ = (P.l A)⁻¹ :=
  (Matrix.inv_eq_right_inv (P.l_mul_inv hA hd)).symm

theorem Respects.inv {P : MTQuotient r s} (hA : P.Respects A) (hd : A.det ≠ 0) : P.Respects A⁻¹ := by
  rw [Respects, P.l_inv hA hd]
  calc
    P.q * A⁻¹ = (P.l A)⁻¹ * (P.l A * P.q) * A⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (P.l_det_ne hA hd)), Matrix.one_mul]
    _ = (P.l A)⁻¹ * P.q := by
      rw [← hA, Matrix.mul_assoc, Matrix.mul_assoc, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one]

theorem q_rat (i : Fin s) (j : Fin r) : ∃ q : ℚ, (q : ℂ) = P.q i j :=
  rational_of_fixed fun σ => congrFun (congrFun (P.rational_q σ) i) j

theorem section_rat (i : Fin r) (j : Fin s) : ∃ q : ℚ, (q : ℂ) = P.sectionMap i j :=
  rational_of_fixed fun σ => congrFun (congrFun (P.rational_section σ) i) j

theorem pull_equations :
    ∃ Q : (Fin s × Fin s) → MvPolynomial (Fin r × Fin r) ℚ, ∀ (g : Mat r) ij,
      MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (Q ij) = P.l g ij.1 ij.2 := by
  classical
  choose L hl using P.q_rat
  choose V hv using P.section_rat
  refine ⟨fun ij => ∑ k, (∑ t, MvPolynomial.C (L ij.1 t) * MvPolynomial.X (t, k)) *
    MvPolynomial.C (V k ij.2), ?_⟩
  intro g ij
  simp [l_apply, Matrix.mul_apply, hl, hv]

theorem respects_equations :
    ∃ R : Set (MvPolynomial (Fin r × Fin r) ℚ), ∀ g : Mat r, P.Respects g ↔
      ∀ f ∈ R, MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0 := by
  classical
  choose L hl using P.q_rat
  obtain ⟨Q, hQ⟩ := P.pull_equations
  let R := fun ij : Fin s × Fin r =>
    ∑ k, MvPolynomial.C (L ij.1 k) * MvPolynomial.X (k, ij.2) -
      ∑ k, Q (ij.1, k) * MvPolynomial.C (L k ij.2)
  refine ⟨range R, fun g => ?_⟩
  have he (i j) : MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (R (i, j)) =
      (P.q * g) i j - (P.l g * P.q) i j := by
    change MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (R (i, j)) = _
    simp only [R, map_sub, map_sum, map_mul, hQ]
    simp [Matrix.mul_apply, hl]
  constructor
  · rintro h _ ⟨⟨i, j⟩, rfl⟩
    rw [he, h, sub_self]
  · intro h
    unfold Respects
    ext i j
    exact sub_eq_zero.mp ((he i j).symm.trans (h _ (mem_range_self _)))

/-- On the respecting invertible matrices the inverse image
of a rational group is a rational group. -/
theorem rational_preimage {G : Set (Mat s)} (hG : RationalGroup G) :
    RationalGroup {g : Mat r | g.det ≠ 0 ∧ P.Respects g ∧ P.l g ∈ G} := by
  constructor
  · obtain ⟨F, hF⟩ := hG.equations
    obtain ⟨Q, hQ⟩ := P.pull_equations
    obtain ⟨R, hR⟩ := P.respects_equations
    refine ⟨R ∪ MvPolynomial.bind₁ Q '' F, ?_⟩
    ext g
    have he (f : MvPolynomial (Fin s × Fin s) ℚ) :
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (MvPolynomial.bind₁ Q f) =
          MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => P.l g ij.1 ij.2) f :=
      (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).trans (by simp only [hQ]; rfl)
    simp only [hF, mem_setOf_eq, mem_union, or_imp, forall_and, forall_mem_image, ← hR, he]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, P.l_det_ne h.2.1 h.1, h.2.2⟩⟩
  · exact ⟨by simp, P.respects_one, by rw [P.l_one]; exact hG.one_mem⟩
  · intro g hg h hh
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hg.1 hh.1, hg.2.1.mul hh.2.1, ?_⟩
    rw [P.l_mul hg.2.1]
    exact hG.mul_mem _ hg.2.2 _ hh.2.2
  · intro g hg
    have hu := isUnit_iff_ne_zero.mpr hg.1
    refine ⟨g⁻¹, ⟨isUnit_iff_ne_zero.mp (g.isUnit_nonsing_inv_det hu), hg.2.1.inv hg.1, ?_⟩,
      g.mul_nonsing_inv hu, g.nonsing_inv_mul hu⟩
    obtain ⟨v, hv, he, _⟩ := hG.inverse_mem _ hg.2.2
    rwa [P.l_inv hg.2.1 hg.1, Matrix.inv_eq_right_inv he]

theorem rational_respects : RationalGroup {g : Mat r | g.det ≠ 0 ∧ P.Respects g} := by
  have he : {g : Mat r | g.det ≠ 0 ∧ P.Respects g ∧ (P.l g).det ≠ 0} =
      {g | g.det ≠ 0 ∧ P.Respects g} := by
    ext g
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, P.l_det_ne h.2 h.1⟩⟩
  rw [← he]
  exact P.rational_preimage rational_GL

variable {P} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {b : Fin s → ℤ} {C : Mat s}
    (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)

include h hB in
theorem Compatible.respects_pointGroup (hA : A ∈ pointGroup w a B) : P.Respects A := by
  refine (hA _ P.rational_respects fun g hg => ⟨torus_invertible w a B hB hg, ?_⟩).2
  obtain ⟨z, hz, he⟩ := hg
  rw [(torusOperator_iff w a B hB z g).mpr he]
  exact h.respects_torusOperator hz

include h hB hC in
theorem Compatible.maps_pointGroup : MapsTo P.l (pointGroup w a B) (pointGroup w b C) := by
  intro A hA
  refine (hA _ (P.rational_preimage (rational_pointGroup w b C hC))
    fun g hg => ⟨torus_invertible w a B hB hg, h.respects_pointGroup hB (torus_le_pointGroup w a B hg), ?_⟩).2.2
  obtain ⟨z, hz, he⟩ := hg
  rw [(torusOperator_iff w a B hB z g).mpr he, h.l_torusOperator hz]
  exact torus_le_pointGroup w b C (torusOperator_mem w b C hC hz)

open scoped Matrix.Norms.Elementwise

private theorem arc_deriv {f : ℂ → Mat r}
    (hf : ∀ i j, AnalyticAt ℂ (fun z => f z i j) 0 ∧ deriv (fun z => f z i j) 0 = A i j) :
    HasDerivAt f A 0 := by
  change HasDerivAt (fun z i j => f z i j) (fun i j => A i j) 0
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  rw [← (hf i j).2]
  exact (hf i j).1.differentiableAt.hasDerivAt

theorem respects_lie_of_forall {G : Set (Mat r)} (hr : ∀ T ∈ G, P.Respects T) (hA : A ∈ lie G) :
    P.Respects A := by
  obtain ⟨f, _, hm, hd⟩ := hA
  let L : Mat r →ₗ[ℂ] Matrix (Fin s) (Fin r) ℂ :=
    { toFun := fun X => P.q * X - P.l X * P.q
      map_add' := fun _ _ => by rw [Matrix.mul_add, map_add, Matrix.add_mul]; abel
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, map_smul, Matrix.smul_mul, ← smul_sub]; rfl }
  let F := L.toContinuousLinearMap
  have he : F ∘ f =ᶠ[𝓝 0] fun _ => 0 := hm.mono fun z hz => sub_eq_zero.mpr (hr (f z) hz)
  have hf : HasDerivAt (F ∘ f) (L A) 0 := F.hasFDerivAt.comp_hasDerivAt _ (arc_deriv hd)
  have hz : L A = 0 := by rw [← hf.deriv, he.deriv_eq, deriv_const]
  exact sub_eq_zero.mp hz

theorem maps_lie_of_mapsTo {G : Set (Mat r)} {H : Set (Mat s)} (hm : MapsTo P.l G H) :
    MapsTo P.l (lie G) (lie H) := by
  rintro X ⟨f, h₀, hg, hf⟩
  let F := P.l.toContinuousLinearMap
  have ha : AnalyticAt ℂ f 0 := by
    change AnalyticAt ℂ (fun z i j => f z i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hf i j).1
  have ha' := (F.analyticAt _).comp ha
  have hd := F.hasFDerivAt.comp_hasDerivAt _ (arc_deriv hf)
  change AnalyticAt ℂ (fun z i j => P.l (f z) i j) 0 at ha'
  change HasDerivAt (fun z i j => P.l (f z) i j) (fun i j => P.l X i j) 0 at hd
  refine ⟨P.l ∘ f, by rw [Function.comp_apply, h₀, P.l_one], hg.mono fun _ h => hm h, fun i j => ?_⟩
  exact ⟨analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha' i) j, (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).deriv⟩

include h hB in
theorem Compatible.respects_lie (hA : A ∈ lie (pointGroup w a B)) : P.Respects A :=
  respects_lie_of_forall (fun _ hA => h.respects_pointGroup hB hA) hA

include h hB hC in
theorem Compatible.maps_lie : MapsTo P.l (lie (pointGroup w a B)) (lie (pointGroup w b C)) :=
  maps_lie_of_mapsTo (h.maps_pointGroup hB hC)

end ZilberPink.Coordinates.MTQuotient
