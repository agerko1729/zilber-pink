import ZilberPink.CMGenericPerturbation
import ZilberPink.WeilHarmonicConjugation
import ZilberPink.RealOrbitGerm
import ZilberPink.LieInclusion
import ZilberPink.PolarizationSum
import ZilberPink.EARecover

/-!
# Density of CM flags in polarized orbits

Approximate the imaginary grading by rational Lie elements. Each is
a small conjugate of a commuting perturbation. Its rational
centralizer preserves the moved flag. Conversely, the real rational
element preserves both the flag and its conjugate, so it commutes
with the grading of any polarized splitting of the moved flag.
The centralizer therefore bounds the point orbit dimension by zero.
-/

namespace ZilberPink.Coordinates.CMGeneric

open Set Module Filter GradeProjection NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {L : Submodule ℂ (Mat r)} {A B T : Mat r}

private def rationalPart (L : Submodule ℂ (Mat r)) : AddSubgroup (Mat r) where
  carrier := {X | X ∈ L ∧ FixedSpan.Fixed X}
  add_mem' h k := ⟨L.add_mem h.1 k.1,fun σ => by rw [Matrix.map_add σ (map_add σ),h.2 σ,k.2 σ]⟩
  zero_mem' := ⟨L.zero_mem,fun _ => by simp⟩
  neg_mem' h := ⟨L.neg_mem h.1,fun σ => by rw [Matrix.map_neg σ (map_neg σ),h.2 σ]⟩

private def realPart (A : Mat r) : Mat r := fun i j => (A i j).re

/-- Rational matrices in a rational subspace approximate every real matrix there. -/
theorem frequently_fixed (hL : RationalSpace L) (hA : A ∈ L)
    (ha : A.map (starRingEnd ℂ) = A) :
    ∃ᶠ T : L in 𝓝 ⟨A,hA⟩, FixedSpan.Fixed T.val := by
  let K := rationalPart L
  have hm (U : Mat r) (hU : U ∈ L) :
      ∀ c : ℂ, realPart (c • U) ∈ K.topologicalClosure := by
    rw [←FixedSpan.span_fixed L hL] at hU
    induction hU using Submodule.span_induction with
    | mem X hX =>
      intro c
      have he : realPart (c • X) = (c.re:ℂ) • X := by
        ext i j
        obtain ⟨q,hq⟩ := rational_of_fixed (fun σ => congrFun (congrFun (hX.2 σ) i) j)
        change ((c * X i j).re : ℂ) = (c.re:ℂ) * X i j
        simp [←hq,Complex.mul_re]
      rw [he]
      let f := fun t : ℝ => (t:ℂ) • X
      have hf : Continuous f := Complex.continuous_ofReal.smul continuous_const
      have hs : range ((↑) : ℚ → ℝ) ⊆ f ⁻¹' (K.topologicalClosure : Set (Mat r)) := by
        rintro _ ⟨q,rfl⟩
        apply subset_closure
        refine ⟨L.smul_mem _ hX.1,fun σ => ?_⟩
        ext i j
        have ht := congrFun (congrFun (hX.2 σ) i) j
        change σ (X i j) = X i j at ht
        change σ (((q:ℝ):ℂ) * X i j) = ((q:ℝ):ℂ) * X i j
        simp [ht]
      exact closure_minimal hs (K.isClosed_topologicalClosure.preimage hf) (Rat.denseRange_cast c.re)
    | zero =>
      intro c
      have he : realPart (c • (0 : Mat r)) = 0 := by ext; simp [realPart]
      rw [he]
      exact K.topologicalClosure.zero_mem
    | add X Y _ _ hx hy =>
      intro c
      have he : realPart (c • (X+Y)) = realPart (c • X) + realPart (c • Y) := by
        rw [smul_add]; ext i j; simp [realPart]
      rw [he]
      exact K.topologicalClosure.add_mem (hx c) (hy c)
    | smul t X _ hx => intro c;rw [smul_smul];exact hx _
  have he : realPart A = A := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun ha i) j)
  have hh : A ∈ closure (K : Set (Mat r)) := by
    have h := hm A hA 1
    rw [one_smul,he] at h
    exact h
  intro h
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨U,hU,hv⟩ := mem_comap.mp h
  obtain ⟨T,hT,ht⟩ := mem_closure_iff_nhds.mp hh _ hU
  exact hv (show (⟨T,ht.1⟩ : L) ∈ Subtype.val ⁻¹' U from hT) ht.2

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem real_parabolic_commutes (hB : Polarized w a Q B)
    (hT : T.map (starRingEnd ℂ) = T) (ht : T ∈ parabolic a B) : Commute (grade w a B) T := by
  have he (v : Vec r) : star (T.mulVec v) = T.mulVec (star v) :=
    (funext fun i => (starRingEnd ℂ).map_mulVec T v i).trans (by rw [hT];rfl)
  apply WeilHarmonic.matrix_eq_of_piece (a:=a) hB.basis
  intro p v hv
  have hu : T.mulVec v ∈ piece a B p := by
    rw [hB.piece_iff_steps] at hv ⊢
    rw [he]
    exact ⟨ht _ _ hv.1,ht _ _ hv.2⟩
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,grade_piece w hB.basis hv,
    grade_piece w hB.basis hu,Matrix.mulVec_smul]

/-- An algebraic criterion for a polarized flag to have orbit dimension zero. -/
theorem rank_zero_of_centralizer (hB : Polarized w a Q B) (hT : FixedSpan.Fixed T)
    (hc : ∀ X, Commute T X → X ∈ parabolic a B) :
    Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0 := by
  let R := (bracket T).ker
  have he (X : Mat r) : X ∈ R ↔ Commute T X := sub_eq_zero
  have hr : RationalSpace R := by
    intro σ X hx
    apply (he _).mpr
    have h := congrArg (fun M : Mat r => M.map σ) ((he _).mp hx).eq
    change (T*X).map σ = (X*T).map σ at h
    rw [Matrix.map_mul,Matrix.map_mul,hT σ] at h
    exact h
  have hd : GradingLie.Closed R := by
    intro X hx Y hy
    have h := (he _).mp hx
    have k := (he _).mp hy
    exact (he _).mpr ((h.mul_right k).sub_right (k.mul_right h))
  have hg : grade w a B ∈ R := (he _).mpr (real_parabolic_commutes hB
    (hT (starRingAut (R:=ℂ))) (hc T (Commute.refl T))).symm
  have hk := GradingLie.rank_le hB.basis hr hd hg
  have hl : R ≤ parabolicSpace a B := fun X hx => hc _ ((he X).mp hx)
  exact le_antisymm (hk.trans_eq (Filtered.rank_eq_zero_of_le hl)) (Filtered.rank_nonneg _ _)

private theorem parabolic_of_deformation (hb : B.det ≠ 0) {E Y : Mat r} (hd : E.det ≠ 0)
    (hc : ∀ S, Commute (Complex.I • grade w a B + Y) S → Commute (Complex.I • grade w a B) S)
    (he : E * (Complex.I • grade w a B + Y) * E⁻¹ = T) (S : Mat r) (hs : Commute T S) :
    S ∈ parabolic a (E*B) := by
  let K := E⁻¹ * S * E
  have hE := isUnit_iff_ne_zero.mpr hd
  have ht : Commute (Complex.I • grade w a B + Y) K := by
    have h := congrArg (fun M : Mat r => E⁻¹ * M * E) hs.eq
    rw [←he] at h
    change (Complex.I • grade w a B + Y) * K = K * (Complex.I • grade w a B + Y)
    simpa only [K,mul_assoc,E.nonsing_inv_mul_cancel_left _ hE,E.nonsing_inv_mul hE,mul_one] using h
  have hk : K * grade w a B = grade w a B * K := by
    apply smul_right_injective (Mat r) Complex.I_ne_zero
    simpa only [smul_mul_assoc,mul_smul_comm] using (hc K ht).symm.eq
  have h := EndHodge.parabolic_of_commute_grade hb _ hk
  intro p v hv
  have him : step a (E*B) p = E.mulVec '' step a B p := columnSpace_mul ..
  rw [him] at hv ⊢
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨K.mulVec u,h _ _ hu,?_⟩
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,show E*K = S*E by
    simp only [K,←mul_assoc,E.mul_nonsing_inv hE,one_mul]]

/-- Nearby orbit frames may be chosen so that every polarized
splitting of the resulting flag has orbit dimension zero. -/
theorem frequently_rank_zero {G : Set (Mat r)} (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    ∃ᶠ F in 𝓝 B, F ∈ orbitFrames a (realIdentityGroup G) B ∧
      ∀ (C : Mat r) (hC : Polarized w a Q C), (∀ p, step a F p = step a C p) →
        Filtered.rank (parabolicSpace a C) (lieSpace (rational_pointGroup w a C hC.basis)) = 0 := by
  let L := lieSpace hG
  let H := Complex.I • grade w a B
  have hH : H ∈ L := L.smul_mem _ (lieSpace_mono (rational_pointGroup w a B hB.basis) hG (pointGroup_le _ _ _ hG hT)
    (grade_mem_lie w a B hB.basis))
  have hc : H.map (starRingEnd ℂ) = H := by
    change WeilHarmonic.conjugateMatrix r (Complex.I • grade w a B) = Complex.I • grade w a B
    rw [WeilHarmonic.conjugateMatrix_I,WeilHarmonic.grade_conj hB,smul_neg,neg_neg]
  have hd := grade_disjoint w a hB.basis
  let f := fun X : L => exp X.val * B
  have hf : Tendsto f (𝓝 0) (𝓝 B) := by
    have hh : AnalyticAt ℂ f 0 := ((exp_analytic _).comp (L.subtypeL.analyticAt _)).fun_mul analyticAt_const
    simpa only [f,Submodule.coe_zero,exp_zero,one_mul] using hh.continuousAt.tendsto
  intro h
  have hU := (hG.eventually_exp_real_orbit hB hT).and (hf.eventually h)
  have hh := eventually_conjugate hd hH (GradingLie.closed_lie hG) hU (centralizer_shrinks hd)
  obtain ⟨T,hT',X,⟨hx,hn⟩,Y,hY,he,hf'⟩ := ((frequently_fixed (GradingLie.rational_lie hG) hH hc).and_eventually hh).exists
  refine hn ⟨hx,fun C hC hstep => rank_zero_of_centralizer hC hT' ?_⟩
  intro S hs p v hv
  have ht := parabolic_of_deformation hB.basis (hG.det_ne (hG.exp_mem X.property)) (hY he) hf' S hs
  rw [←hstep p] at hv ⊢
  exact ht p v hv

end
end ZilberPink.Coordinates.CMGeneric
