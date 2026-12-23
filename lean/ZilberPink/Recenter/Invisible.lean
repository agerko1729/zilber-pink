import ZilberPink.Recenter.Split
import ZilberPink.SpinDimensionSupported

/-!
# Splitting off the moving ideal of Hodge type (0,0)
-/

/-!
## Detecting the invisible ideal uniformly near the marking

Injectivity of the middle projector on the original middle piece persists
in both directions. This detects the same maximal ideal of flag-preserving
operators at every sufficiently close fiber.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix PuncturedLine
open scoped Matrix.Norms.Elementwise
open private parts_grade_zero from ZilberPink.GaugeRigidityFactor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)
    {a : Fin D.s → ℤ} {B C : Mat D.s}

private theorem ideal_middle (I : LieIdeal ℂ (D.movingLie ℂ)) (hB : B.det ≠ 0)
    (hg : ∃ u, D.E.adjointMap ℂ u = grade 0 a B)
    (hI : ∀ v ∈ D.idealCoordinates I, D.E.adjointMap ℂ v ∈ parabolic a B)
    {v : Vec D.s} (hv : v ∈ D.idealCoordinates I) : v ∈ piece a B 0 := by
  letI := D.isKilling_movingLie ℂ
  obtain ⟨u, hu⟩ := hg
  have hm : D.movingLieEquiv ℂ (D.E.br ℂ u v) ∈ I := by
    rw [D.movingLieEquiv_br]
    exact I.lie_mem hv
  have ho : D.movingLieEquiv ℂ (D.E.br ℂ u v) ∈ I.killingCompl := by
    rw [LieIdeal.mem_killingCompl]
    intro y hy
    obtain ⟨w, rfl⟩ := (D.movingLieEquiv ℂ).surjective y
    rw [← D.killing_eq, D.E.killing_apply, D.E.adjoint_br ℂ D.moving_br_matrix, hu]
    exact GradeProjection.trace_mul_bracket 0 hB (hI w hy) (hI v hv)
  have he : D.movingLieEquiv ℂ (D.E.br ℂ u v) ∈ I ⊓ I.killingCompl := ⟨hm, ho⟩
  rw [I.isCompl_killingCompl.inf_eq_bot, LieSubmodule.mem_bot] at he
  apply piece_zero_of_grade hB
  rw [← hu, D.E.adjoint_mulVec]
  exact (D.movingLieEquiv ℂ).injective (he.trans (map_zero _).symm)

theorem inner_preserves_ideal (I : LieIdeal ℂ (D.movingLie ℂ)) {T : Mat D.s}
    (h : ∃ u, D.E.adjointMap ℂ u = T) {v : Vec D.s} (hv : v ∈ D.idealCoordinates I) :
    T.mulVec v ∈ D.idealCoordinates I := by
  obtain ⟨u, rfl⟩ := h
  change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ u).mulVec v) ∈ I
  rw [D.E.adjoint_mulVec, D.movingLieEquiv_br]
  exact I.lie_mem hv

private theorem transfer_middle (I : LieIdeal ℂ (D.movingLie ℂ))
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hg : ∃ u, D.E.adjointMap ℂ u = grade 0 a C)
    (hd : (parts a C 0 - parts a B 0 + 1).det ≠ 0)
    (hI : ∀ v ∈ D.idealCoordinates I, v ∈ piece a B 0) {v : Vec D.s}
    (hv : v ∈ D.idealCoordinates I) : (grade 0 a C).mulVec v = 0 := by
  let w := (grade 0 a C).mulVec v
  let L := parts a C 0 - parts a B 0 + 1
  have hb : (parts a B 0).mulVec w = w :=
    (parts_piece hB (hI _ (D.inner_preserves_ideal I hg hv)) 0).trans (if_pos rfl)
  have hc : (parts a C 0).mulVec w = 0 := by
    rw [show w = (grade 0 a C).mulVec v from rfl, mulVec_mulVec, parts_grade_zero hC, zero_mulVec]
  have he : L.mulVec w = 0 := by
    unfold L
    rw [add_mulVec, sub_mulVec, one_mulVec, hb, hc, sub_add_cancel]
  simpa only [mulVec_mulVec, L.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), one_mulVec, mulVec_zero]
    using congrArg L⁻¹.mulVec he

theorem near_invisible :
    let U := D.moving.variation
    M.Near z (fun y => (U.H z y).det ≠ 0 ∧
      (∃ v, D.E.adjointMap ℂ v = grade 0 U.label (U.H z y)) ∧
      (∀ v ∈ D.invisible, (grade 0 U.label (U.H z y)).mulVec v = 0) ∧
      ∀ I : LieIdeal ℂ (D.movingLie ℂ), I ≤ D.flatIdeal ↔
        ∀ v ∈ D.idealCoordinates I, D.E.adjointMap ℂ v ∈ parabolic U.label (U.H z y)) := by
  let W := D.moving.variation
  let K := fun y => parts W.label (W.H z y) 0
  have hp : M.Near z (HorizontalExtension.PlotHodgeAt M W.weight W.label (W.Q z) (W.H z)) := by
    apply (W.openPatch z z (W.covers z)).mono
    intro y hy
    refine ⟨W.polarized z y hy, fun d f hf he => ?_⟩
    exact W.transversality z d f hf (hf.eventually_of_near (he.symm ▸ W.openPatch z y hy))
  have hc : ContinuousAt (K ∘ M.value) (M.point z) :=
    continuousAt_pi.mp (HorizontalExtension.continuous_parts hs hp) 0
  have hn (L : X → Mat D.s) (hl : ContinuousAt (L ∘ M.value) (M.point z)) (he : L z = 1) :
      M.Near z (fun y => (L y).det ≠ 0) := by
    have hd : ContinuousAt (fun t => (L (M.value t)).det) (M.point z) :=
      continuous_id.matrix_det.continuousAt.comp hl
    exact (M.eventually_point_iff z _).mp (hd.eventually_ne (by simp [he]))
  have hl := hn (fun y => K y - K z + 1) ((hc.sub continuousAt_const).add continuousAt_const) (by simp)
  have hr := hn (fun y => K z - K y + 1) ((continuousAt_const.sub hc).add continuousAt_const) (by simp)
  have hb := (W.polarized z z (W.covers z)).basis
  refine (hl.and (hr.and D.near_grade_inner)).mono ?_
  rintro y ⟨ha, he, hy, hg⟩
  have h₀ (v : Vec D.s) (hv : v ∈ D.invisible) : (grade 0 W.label (W.H z y)).mulVec v = 0 :=
    D.transfer_middle D.flatIdeal hb hy hg ha (fun _ hv => D.flatIdeal_piece_zero hv) hv
  refine ⟨hy, hg, h₀, fun I => ⟨?_, ?_⟩⟩
  · intro h v hv
    obtain ⟨u, hu⟩ := hg
    have hz := h₀ v (h hv)
    rw [← hu, D.E.adjoint_mulVec] at hz
    have ht := D.E.adjoint_br ℂ D.moving_br_matrix u v
    rw [hz, map_zero, hu] at ht
    exact EndHodge.parabolic_of_commute_grade (w := 0) hy _ (sub_eq_zero.mp ht.symm).symm
  intro h
  apply (D.le_flatIdeal_iff I).mpr
  intro v hv
  exact piece_zero_of_grade hb (D.transfer_middle I hy hb D.grade_inner he
    (fun _ hv => D.ideal_middle I hy hg h hv) hv)

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## Filtered semilinear maps preserve the invisible splitting

Every Lie ideal is defined over the algebraic numbers. Pulling back
the invisible ideal along a bracket automorphism and testing the flag
at one fiber proves invariance there. Killing orthogonality gives the
same invariance for the complementary ideal.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem arithmetic_preserves_ideal (I : LieIdeal ℂ (D.movingLie ℂ)) (σ : ArithmeticAut)
    {v : Vec D.s} (hv : v ∈ D.idealCoordinates I) : σ ∘ v ∈ D.idealCoordinates I := by
  have h : D.idealCoordinates I ≤ D.idealCoordinates (D.pullIdeal I σ.toRingEquiv) := by
    rw [← D.ideal_algebraic I, Submodule.span_le]
    rintro w ⟨hw, ha⟩
    apply (D.mem_pullIdeal I σ.toRingEquiv w).mpr
    rwa [show σ.toRingEquiv ∘ w = w from funext fun j => σ.fix (ha j)]
  exact (D.mem_pullIdeal ..).mp (h hv)

private theorem step_comparison {s : ℕ} {a : Fin s → ℤ} {H E : Mat s} {σ : ArithmeticAut}
    (hd : E.det ≠ 0) {q : ℤ} (he : step a H q = step a (E * H.map σ) q) (v : Vec s) :
    E.mulVec (σ ∘ v) ∈ step a H q ↔ v ∈ step a H q := by
  have h (u : Vec s) : (E * H.map σ).mulVec (σ ∘ u) = E.mulVec (σ ∘ H.mulVec u) := by
    rw [← mulVec_mulVec]
    exact congrArg E.mulVec (funext fun j => (σ.toRingHom.map_mulVec H u j).symm)
  constructor
  · intro hv
    rw [he] at hv
    obtain ⟨u, hu, hu'⟩ := hv
    refine ⟨σ.symm ∘ u, fun i hi => by simp [hu i hi], ?_⟩
    have ht := h (σ.symm ∘ u)
    rw [show σ ∘ (σ.symm ∘ u) = u from funext fun j => σ.apply_symm_apply _, hu'] at ht
    have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hd))
    exact funext fun j => σ.injective (congrFun (hi ht.symm) j)
  rintro ⟨u, hu, rfl⟩
  rw [he]
  exact ⟨σ ∘ u, fun i hi => by simp [hu i hi], h u⟩

theorem preserves_invisible_split {a : Fin D.s → ℤ} {H E : Mat D.s} {σ : ArithmeticAut}
    (hI : ∀ I : LieIdeal ℂ (D.movingLie ℂ), I ≤ D.flatIdeal ↔
      ∀ v ∈ D.idealCoordinates I, D.E.adjointMap ℂ v ∈ parabolic a H)
    (hd : E.det ≠ 0)
    (hb : FlagJets.Recenter.Intertwines σ (D.E.adjointMap ℂ) (D.E.adjointMap ℂ) E)
    (hF : ∀ q, step a H q = step a (E * H.map σ) q) :
    MapsTo E.mulVec D.invisible D.invisible ∧
      MapsTo E.mulVec (D.idealCoordinates D.flatIdeal.killingCompl)
        (D.idealCoordinates D.flatIdeal.killingCompl) := by
  have hE : E ∈ D.E.bracketGroup := by
    refine ⟨hd, fun u v => ?_⟩
    have h (x : Vec D.s) : σ ∘ (σ.symm ∘ x) = x := funext fun j => σ.apply_symm_apply _
    have ht := hb (σ.symm ∘ u) (σ.symm ∘ v)
    rw [h, h, D.E.adjoint_mulVec, D.E.adjoint_mulVec] at ht
    have hc : σ ∘ D.E.br ℂ (σ.symm ∘ u) (σ.symm ∘ v) = D.E.br ℂ u v := by
      have he := D.conjugate_br σ.toRingEquiv (σ.symm ∘ u) (σ.symm ∘ v)
      change _ = D.E.br ℂ (σ ∘ (σ.symm ∘ u)) (σ ∘ (σ.symm ∘ v)) at he
      rwa [h, h] at he
    rwa [hc] at ht
  let e := D.movingLieEquiv ℂ
  let f := e.toLinearMap.comp (E.mulVecLin.comp e.symm.toLinearMap)
  have he (v) : f (e v) = e (E.mulVec v) := by
    change e (E.mulVec (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hf (v w) : f ⁅v, w⁆ = ⁅f v, f w⁆ := by
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    have h (u t) : ⁅e u, e t⁆ = e (D.E.br ℂ u t) := (D.movingLieEquiv_br ℂ u t).symm
    rw [h, he, he, he, h, hE.2]
  let F : D.movingLie ℂ →ₗ⁅ℂ⁆ D.movingLie ℂ := { toLinearMap := f, map_lie' := hf _ _ }
  let K := D.flatIdeal.comap F
  have hk (v) : e v ∈ K ↔ E.mulVec v ∈ D.invisible := by
    change f (e v) ∈ D.flatIdeal ↔ e (E.mulVec v) ∈ D.flatIdeal
    rw [he]
  have hle : K ≤ D.flatIdeal := by
    apply (hI K).mpr
    intro v hv
    have hu := (hk _).mp (D.arithmetic_preserves_ideal K σ hv)
    have ht := (hI _).mp le_rfl (E.mulVec (σ ∘ v)) hu
    intro q w hw
    apply (step_comparison hd (hF q) _).mp
    rw [hb]
    exact ht q _ ((step_comparison hd (hF q) w).mpr hw)
  have hi (v) (hv : E.mulVec v ∈ D.invisible) : v ∈ D.invisible := hle ((hk v).mpr hv)
  have heunit := (isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hd)
  have hsur := mulVec_surjective_iff_isUnit.mpr heunit
  constructor
  · let g := LinearEquiv.ofBijective E.mulVecLin ⟨mulVec_injective_of_isUnit heunit, hsur⟩
    have h : D.invisible.comap g.toLinearMap = D.invisible := by
      refine Submodule.eq_of_le_of_finrank_eq hi ?_
      rw [Submodule.comap_equiv_eq_map_symm, g.symm.finrank_map_eq]
    intro v hv
    change v ∈ D.invisible.comap g.toLinearMap
    rwa [h]
  intro v hv
  apply D.flatIdeal.mem_killingCompl.mpr
  intro y hy
  obtain ⟨u, rfl⟩ := e.surjective y
  obtain ⟨w, rfl⟩ := hsur u
  exact (D.killing_eq ℂ _ _).symm.trans ((GroupRigidity.killing_invariant D hE w v).trans
    ((D.killing_eq ℂ w v).trans (D.flatIdeal.mem_killingCompl.mp hv _ (hi w hy))))

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## Normalizing the invisible summand

Use the projector along the Killing complement. Both ideals are defined
over the algebraic numbers, so the projector also gives coordinates
fixed by arithmetic conjugation. Replacing the action on its image
by the identity leaves the transported filtration unchanged.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set FlagJets.Recenter
open private steps from ZilberPink.FlagJets.Preservation
noncomputable section

private theorem normalize_projection {s : ℕ} {a : Fin s → ℤ} {H P E : Mat s} {σ : ArithmeticAut}
    (hH : H.det ≠ 0) (hP : P * P = P) (hE : E.det ≠ 0) (hc : P * E = E * P)
    (h₁ : P * grade 0 a H = 0) (h₂ : grade 0 a H * P = 0)
    (hF : ∀ q, step a H q = step a (E * H.map σ) q) :
    ∃ T : Mat s, T.det ≠ 0 ∧ (1-P)*T = (1-P)*E ∧ P*T = P ∧
      ∀ q, step a H q = step a (T * H.map σ) q := by
  have hu := isUnit_iff_ne_zero.mpr hE
  have hi : P * E⁻¹ = E⁻¹ * P := by
    calc
      _ = E⁻¹ * (E * P) * E⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hu]
      _ = _ := by rw [← hc, mul_assoc, mul_nonsing_inv_cancel_right _ _ hu]
  let T := P + (1-P)*E
  have hpt : P*T = P := by
    simp only [T, mul_add, ← mul_assoc, mul_sub, mul_one, hP, sub_self, zero_mul, add_zero]
  have hqt : (1-P)*T = (1-P)*E := by
    rw [sub_mul, one_mul, hpt]
    exact add_sub_cancel_left _ _
  have ht : T.det ≠ 0 := by
    refine ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp ?_)).ne_zero
    apply (injective_iff_map_eq_zero T.mulVecLin).mpr
    intro v hv
    change T.mulVec v = 0 at hv
    have hp : P.mulVec v = 0 := by rw [← hpt, ← mulVec_mulVec, hv, mulVec_zero]
    have he : E.mulVec v = 0 := by
      simpa only [T, add_mulVec, sub_mul, one_mul, hc, sub_mulVec, ← mulVec_mulVec,
        hp, mulVec_zero, zero_add, sub_zero] using hv
    exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det E).mpr hu) (he.trans (mulVec_zero E).symm)
  let A := T * E⁻¹
  have ha : A.det ≠ 0 := by
    rw [show A = T * E⁻¹ from rfl, det_mul]
    exact mul_ne_zero ht (E.isUnit_nonsing_inv_det hu).ne_zero
  have he : A = P * E⁻¹ + (1-P) := by
    simp only [A, T, add_mul, mul_assoc, E.mul_nonsing_inv hu, mul_one]
  have hg : A ∈ parabolicSpace a H := by
    apply EndHodge.parabolic_of_commute_grade (w := 0) hH
    calc
      A * grade 0 a H = grade 0 a H := by
        rw [he, hi, add_mul, mul_assoc, h₁, mul_zero, sub_mul, one_mul, h₁, sub_zero, zero_add]
      _ = grade 0 a H * A := by
        rw [he, mul_add, ← mul_assoc, h₂, zero_mul, mul_sub, mul_one, h₂, sub_zero, zero_add]
  refine ⟨T, ht, hqt, hpt, fun q => ?_⟩
  have hte : T = A * E := by simp only [A, mul_assoc, E.nonsing_inv_mul hu, mul_one]
  rw [hte, mul_assoc, step_mul, ← hF, (steps ha).mp hg]

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    (D : V.MonodromySplit B.smooth z)

/-- The projector onto an ideal along its Killing complement is
defined over the algebraic numbers and commutes with every endomorphism
preserving both summands. -/
theorem projector_ideal (I : LieIdeal ℂ (D.movingLie ℂ)) :
    let S := D.idealCoordinates I
    let N := D.idealCoordinates I.killingCompl
    ∃ P : Mat D.s, P * P = P ∧ (∀ v, P.mulVec v ∈ S) ∧
      (∀ v ∈ S, P.mulVec v = v) ∧ (∀ σ : ArithmeticAut, P.map σ = P) ∧
      ∀ E : Mat D.s, MapsTo E.mulVec S S → MapsTo E.mulVec N N → P * E = E * P := by
  let S := D.idealCoordinates I
  let N := D.idealCoordinates I.killingCompl
  have hc : IsCompl S N := Fuchsian.SpinSquare.Dimension.coordinates_compl D I
  let f := S.projection N hc
  let P := LinearMap.toMatrix' f
  have he (v) : P.mulVec v = f v := LinearMap.toMatrix'_mulVec _ _
  have hm (v) : P.mulVec v ∈ S := by rw [he]; exact Submodule.projection_apply_mem hc v
  have hi (v) (hv : v ∈ S) : P.mulVec v = v :=
    (he v).trans (Submodule.projection_apply_left hc ⟨v, hv⟩)
  have hj (v) (hv : v ∈ N) : P.mulVec v = 0 :=
    (he v).trans (Submodule.projection_apply_of_mem_right hc hv)
  have h (v : Vec D.s) : ∃ u ∈ S, ∃ w ∈ N, u + w = v := by
    apply Submodule.mem_sup.mp
    rw [hc.sup_eq_top]
    trivial
  refine ⟨P, ?_, hm, hi, ?_, ?_⟩
  · exact Matrix.ext_iff_mulVec.mpr fun v => by rw [← mulVec_mulVec, hi _ (hm v)]
  · intro σ
    have hk (v : Vec D.s) : (P.map σ).mulVec v = σ ∘ P.mulVec (σ.symm ∘ v) := by
      have ht := funext (σ.toRingHom.map_mulVec P (σ.symm ∘ v))
      change σ ∘ P.mulVec (σ.symm ∘ v) = (P.map σ).mulVec (σ ∘ (σ.symm ∘ v)) at ht
      rw [show σ ∘ (σ.symm ∘ v) = v from funext fun j => σ.apply_symm_apply _] at ht
      exact ht.symm
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    obtain ⟨u, hu, w, hw, rfl⟩ := h v
    rw [mulVec_add, mulVec_add, hk u, hk w, hi _ (D.arithmetic_preserves_ideal I σ.symm hu),
      hj _ (D.arithmetic_preserves_ideal I.killingCompl σ.symm hw), hi u hu, hj w hw]
    ext; simp
  intro E hS hN
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  obtain ⟨u, hu, w, hw, rfl⟩ := h v
  rw [← mulVec_mulVec _ P E, ← mulVec_mulVec _ E P, mulVec_add E, mulVec_add P, mulVec_add P,
    hi u hu, hj w hw, add_zero, hi _ (hS hu), hj _ (hN hw), add_zero]

private theorem bracket_projection {P : Mat D.s} (hP : P * P = P)
    (h : ∀ v, P * D.E.adjointMap ℂ v = D.E.adjointMap ℂ v * P) (u v : Vec D.s) :
    P.mulVec (D.E.br ℂ u v) = D.E.br ℂ (P.mulVec u) (P.mulVec v) := by
  have hs (x y : Vec D.s) : D.E.br ℂ x y = -D.E.br ℂ y x := by
    apply (D.movingLieEquiv ℂ).injective
    rw [map_neg, D.movingLieEquiv_br, D.movingLieEquiv_br, lie_skew]
  have hr (x y : Vec D.s) : P.mulVec (D.E.br ℂ x y) = D.E.br ℂ x (P.mulVec y) := by
    rw [← D.E.adjoint_mulVec, ← D.E.adjoint_mulVec, mulVec_mulVec, h, mulVec_mulVec]
  have hl (x y : Vec D.s) : P.mulVec (D.E.br ℂ x y) = D.E.br ℂ (P.mulVec x) y := by
    rw [hs x y, mulVec_neg, hr, hs (P.mulVec x) y]
  rw [← hl, ← hr, mulVec_mulVec, hP]

private theorem normalized_intertwines {P E T : Mat D.s} {σ : ArithmeticAut}
    (hP : P * P = P) (h : ∀ v, P * D.E.adjointMap ℂ v = D.E.adjointMap ℂ v * P)
    (hE : FlagJets.Recenter.Intertwines σ (D.E.adjointMap ℂ) (D.E.adjointMap ℂ) E)
    (hpt : P*T = P) (hqt : (1-P)*T = (1-P)*E) :
    FlagJets.Recenter.Intertwines σ (D.E.adjointMap ℂ) (D.E.adjointMap ℂ) T := by
  let Q := 1 - P
  have hQ : Q * Q = Q := by simp [Q, sub_mul, mul_sub, hP]
  have hj (v) : Q * D.E.adjointMap ℂ v = D.E.adjointMap ℂ v * Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, h]
  have hp (v) : P.mulVec (T.mulVec v) = P.mulVec v := by rw [mulVec_mulVec, hpt]
  have hq (v) : Q.mulVec (T.mulVec v) = Q.mulVec (E.mulVec v) := by
    rw [mulVec_mulVec, mulVec_mulVec, show Q * T = Q * E from hqt]
  intro u v
  have he := hE u v
  simp only [D.E.adjoint_mulVec] at he ⊢
  have ha : σ ∘ D.E.br ℂ u v = D.E.br ℂ (σ ∘ u) (σ ∘ v) := D.conjugate_br σ.toRingEquiv u v
  have eq (x y : Vec D.s) (hx : P.mulVec x = P.mulVec y) (hy : Q.mulVec x = Q.mulVec y) :
      x = y := by
    simpa only [Q, sub_mulVec, one_mulVec, hx, sub_left_inj] using hy
  apply eq
  · simp only [hp, ha, D.bracket_projection hP h]
  simp only [hq, he, D.bracket_projection hQ hj]

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
## A flat projector onto the invisible ideal

Transport preserves the germ of the filtration and the Lie bracket.
The projector onto the invisible ideal along its Killing complement
is determined by its image and commutation with every inner action.
It therefore commutes with transport between any two markings.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set FlagJets.Recenter
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
  (D : V.MonodromySplit B.smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

private theorem projector_unique {P Q : Mat D.s}
    (hP : ∀ v, Commute P (J v)) (hQ : ∀ v, Commute Q (J v))
    (hpq : P * Q = Q) (hqp : Q * P = P) : P = Q := by
  have hp (v) := Arithmetic.centralizer_adjoint J D.adjoint_antisymmetric hP v
  have hq (v) := Arithmetic.centralizer_adjoint J D.adjoint_antisymmetric hQ v
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  apply D.adjointMap_injective ℂ
  calc
    _ = Q * J (P.mulVec v) := by rw [hp, ← mul_assoc, hqp]
    _ = J (P.mulVec v) * Q := (hQ _).eq
    _ = J (Q.mulVec v) := by rw [hp, hq, mul_assoc, ← (hQ v).eq, ← mul_assoc, hpq]

private theorem projector_transport (P : B.X → Mat D.s)
    (hf : ∀ x v, (U).FlatFlagGerm x x (J ((P x).mulVec v)))
    (hi : ∀ x v, (U).FlatFlagGerm x x (J v) → (P x).mulVec v = v)
    (ha : ∀ x v, Commute (P x) (J v))
    (x y : B.X) (γ : Path (B.M.point y) (B.M.point x)) :
    P x * ((U).transportChange γ).l = ((U).transportChange γ).l * P y := by
  let e := (U).transportChange γ
  have he (v) : e.act (J v) = J (e.l.mulVec v) := by
    change e.l * J v * e.v = _
    rw [← D.flat_bracket γ v, mul_assoc, e.lv, mul_one]
  have ht (v) : (U).FlatFlagGerm y y (J v) ↔ (U).FlatFlagGerm x x (J (e.l.mulVec v)) := by
    rw [← he]
    exact (U).flatFlagGerm_along B.smooth γ _
  have hv (v : Vec D.s) : e.l.mulVec (e.v.mulVec v) = v := by rw [mulVec_mulVec, e.lv, one_mulVec]
  let Q := e.l * P y * e.v
  have hpq : P x * Q = Q := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec]
    apply hi
    simp only [Q, ← mulVec_mulVec]
    exact (ht _).mp (hf _ _)
  have hqp : Q * P x = P x := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have h := (ht (e.v.mulVec ((P x).mulVec v))).mpr (by rw [hv]; exact hf _ _)
    simp only [Q, ← mulVec_mulVec, hi y _ h, hv]
  have hQ (v) : Commute Q (J v) := by
    have hh : J v = e.act (J (e.v.mulVec v)) := by rw [he, hv]
    change e.act (P y) * J v = J v * e.act (P y)
    rw [hh, ← e.act_mul, ← e.act_mul, (ha y _).eq]
  change P x * e.l = e.l * P y
  rw [D.projector_unique (ha x) hQ hpq hqp, show Q = e.l * P y * e.v from rfl, mul_assoc, e.vl, mul_one]

/-- The projectors commute with every transport. At a nearby point,
replace the semilinear comparison on the invisible ideal by the
coefficient automorphism in these coordinates. The resulting comparison still
intertwines the bracket and the filtration. -/
theorem flat_projection :
    ∃ P : B.X → Mat D.s,
      (∀ x v, (U).FlatFlagGerm x x (J ((P x).mulVec v))) ∧
      (∀ (x : B.X) (σ : ArithmeticAut), (P x).map σ = P x) ∧
      (∀ (x y : B.X) (γ : Path (B.M.point y) (B.M.point x)),
        P x * ((U).transportChange γ).l = ((U).transportChange γ).l * P y) ∧
      ∀ x, P x * P x = P x ∧
        (∀ v, (U).FlatFlagGerm x x (J v) → (P x).mulVec v = v) ∧
        B.M.Near x (fun y => ∀ (σ : ArithmeticAut) (E : Mat D.s), E.det ≠ 0 →
          Intertwines σ J J E →
          (∀ q, step (U).label ((U).H x y) q = step (U).label (E * ((U).H x y).map σ) q) →
          P x * E = E * (P x).map σ ∧
          let T := P x + (1 - P x) * E
          T.det ≠ 0 ∧ Intertwines σ J J T ∧ (1 - P x) * T = (1 - P x) * E ∧
          P x * T = (P x).map σ ∧
          ∀ q, step (U).label ((U).H x y) q = step (U).label (T * ((U).H x y).map σ) q) := by
  let G := fun x => pullSplit (A := B) (B := B) B.M.regular_id D x rfl rfl
  have he (x y : B.X) : (G x).moving.variation.H x y = (U).H x y :=
    split_H (A := B) (B := B) B.M.regular_id D x rfl rfl y
  choose P hP hm hi hσ hc using fun x => (G x).projector_ideal (G x).flatIdeal
  change B.X → Mat D.s at P
  have hh (x : B.X) (v : Vec D.s) :
      v ∈ (G x).idealCoordinates (G x).flatIdeal ↔ (U).FlatFlagGerm x x (J v) := by
    refine ((G x).mem_flatIdeal_iff v).trans ?_
    change B.M.Near x (fun y => J v ∈ parabolicSpace (U).label ((G x).moving.variation.H x y)) ↔ _
    simp only [he]
    rfl
  have hfix (x : B.X) (v : Vec D.s) (hv : (U).FlatFlagGerm x x (J v)) : (P x).mulVec v = v :=
    hi x v ((hh x v).mpr hv)
  have ha (x : B.X) (v : Vec D.s) : Commute (P x) (J v) := hc x _
    (fun _ hv => (G x).inner_preserves_ideal _ ⟨v, rfl⟩ hv)
    (fun _ hv => (G x).inner_preserves_ideal _ ⟨v, rfl⟩ hv)
  have hr (x : B.X) (v : Vec D.s) := (hh x _).mp (hm x v)
  refine ⟨P, hr, hσ, D.projector_transport P hr hfix ha,
    fun x => ⟨hP x, hfix x, ?_⟩⟩
  refine (G x).near_invisible.mono ?_
  rintro y ⟨hy, hg, hz, hI⟩ σ E hd hb hF
  rw [he] at hy hg hz hI
  obtain ⟨hS, hN⟩ := (G x).preserves_invisible_split hI hd hb hF
  have hE := hc x E hS hN
  let L : Mat D.s := grade 0 (U).label ((U).H x y)
  have hL : P x * L = L * P x := hc x L
    (fun _ hv => (G x).inner_preserves_ideal _ hg hv)
    (fun _ hv => (G x).inner_preserves_ideal _ hg hv)
  have h₀ : L * P x = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact hz _ (hm x v)
  obtain ⟨T, ht, hqt, hpt, hf⟩ := normalize_projection hy (hP x) hd hE (hL.trans h₀) h₀ hF
  have heT : P x + (1 - P x) * E = T := by rw [← hqt, sub_mul, one_mul, hpt, add_sub_cancel]
  refine ⟨hE.trans (congrArg (fun A : Mat D.s => E * A) (hσ x σ).symm), ?_⟩
  rw [heT]
  exact ⟨ht, normalized_intertwines D (hP x) (fun v => (ha x v).eq) hb hpt hqt, hqt,
    hpt.trans (hσ x σ).symm, hf⟩

end
end ZilberPink.Coordinates.Variation.MonodromySplit
