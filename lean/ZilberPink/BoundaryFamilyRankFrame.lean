import ZilberPink.BoundaryFamilyNormal
import ZilberPink.BoundaryFamilyCyclic
import ZilberPink.BoundaryFamilyRankShear

/-! An arithmetic end in presented coordinates. Its normalized
residue and polynomial filtration representatives are taken from an
ambient specialization chart. The comparison itself need only exist
on a holomorphic parameterization through the center. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Matrix Coordinates PlaneVariation PlaneFlag HodgeMinors BoundaryPositivity
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r n h : ℕ} {x : Vec h} {C : Specialization.Chart x n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {f : E → Vec n}
  {H : Data E r} {g : E → ℂ → ℂ} {F : E × ℂ → Mat r} {T : ℂ × E → Mat r}

structure ArithmeticEnd (C : Specialization.Chart x n) (f : E → Vec n)
    (H : Data E r) (s : E) (g : E → ℂ → ℂ) (a : Fin r → ℤ) (F : E × ℂ → Mat r) where
  model : Normal H s g
  residue : Vec n → Mat r
  regular : ArithmeticKernel.Regular C residue
  value : ∀ᶠ y in 𝓝 s, model.N y = residue (f y)
  scale : ℂ
  nonzero : scale ≠ 0
  flag : Vec n → PolMat r
  poly : PolyFrame C flag
  presents : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 →
    let B := evaluate (flag (f t.2)) (scale*t.1)
    B.det ≠ 0 ∧ ∀ i, step a B i = step a (model.K t * F (t.2,g t.2 t.1)) i

variable {P : Finset ℂ} {V : Variation (AffineLine.model P) r} {p : Pole P}
  (J : V.EndBasis (line P) p) (R : Realization V (H.coeff s))
  (D : ArithmeticEnd C f H s g V.label F)

private theorem nonsingular_erase {B : Mat r} (M : Residue.Data B) {U : Mat r} {L : Fin M.m → Mat r}
    (hd : U.det ≠ 0) (he : ∀ i, U * L i = pieces M i * U) {z : ℂ} (hz : z ≠ 0) : (erase L z).det ≠ 0 := by
  have hh := congrArg Matrix.det (intertwines_erase he z)
  rw [det_mul,det_mul,erase_eq M hz,det_smul] at hh
  exact right_ne_zero_of_mul (hh.trans_ne (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (M.P_det hz))).ne_zero) hd))

include D in
theorem ArithmeticEnd.ramified (hg : g s = axis p) (hT : H.Link s g T) :
    ∃ (N : Vec n → Mat r) (B : Vec n → PolMat r) (A : ℂ × E → Mat r) (δ c : ℂ),
      ArithmeticKernel.Regular C N ∧ PolyFrame C B ∧ AnalyticAt ℂ A (0,s) ∧ δ ≠ 0 ∧ c ≠ 0 ∧
      (∀ᶠ y in 𝓝 s, (A (0,y)).det ≠ 0 ∧ A (0,y)*N (f y) = (c • (-J.G.D.N)) * A (0,y)) ∧
      ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 →
        let K := evaluate (B (f t.2)) (δ*t.1)
        K.det ≠ 0 ∧ ∀ i, step V.label (A t * K) i = step V.label (cyclicFrame J R g T F t) i := by
  let M := J.G.D
  obtain ⟨U,hU,hu,hN⟩ := D.model.exists_comparison J R hg hT
  obtain ⟨ps,n',hp,hn⟩ := exists_residue_polynomials M
  let L := fun y i => Polynomial.aeval (D.residue y) (ps i)
  let N := fun y => Polynomial.aeval (D.residue y) n'
  let c := -(turn⁻¹*(M.m:ℂ)⁻¹)
  have hE : ∀ᶠ y in 𝓝 s, (U (0,y)).det ≠ 0 ∧ U (0,y)*N (f y) = residuePart M * U (0,y) ∧
      ∀ i, U (0,y)*L (f y) i = pieces M i * U (0,y) := by
    filter_upwards [hN,D.value] with y hy he
    rw [he] at hy
    have hs : U (0,y)*D.residue (f y) = (turn⁻¹ • M.L)*U (0,y) := hy.2
    exact ⟨hy.1,by rw [←hn];exact apply_rat_matrix hs n',fun i => by rw [←hp i];exact apply_rat_matrix hs (ps i)⟩
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq D.scale M.pos
  have hd : δ ≠ 0 := fun he => D.nonzero (by rw [←hδ,he,zero_pow M.pos.ne'])
  obtain ⟨A,hA,he,ha⟩ := cyclic_comparison M hU hE.self_of_nhds.1 δ
  let B := fun y => shearPoly (L y) (D.flag y)
  refine ⟨N,B,A,δ,c,regular_aeval D.regular n', D.poly.shear (fun i => regular_aeval D.regular (ps i)),hA,
    hd,neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero turn_ne) (inv_ne_zero M.m_ne)),?_,?_⟩
  · filter_upwards [hE] with y hy
    rw [he,det_mul]
    refine ⟨mul_ne_zero (M.P_det hd) hy.1,?_⟩
    have hc : c • (-J.G.D.N) = residuePart M := by simp [c,residuePart,M]
    rw [hc,mul_assoc,hy.2.1,←mul_assoc,residuePart,←((P_commute M δ).smul_left (turn⁻¹*(M.m:ℂ)⁻¹)).eq,mul_assoc]
  filter_upwards [ha,(continuous_snd.tendsto ((0:ℂ),s)).eventually hE,
    (powerMap_limit M.pos).eventually (hu.and (D.presents.and D.model.gauge))] with t ha hy hh ht
  have hz := mul_ne_zero hd ht
  have hq := pow_ne_zero M.m ht
  have hK := (hh.2.2 hq).1
  have hv := hh.2.1 hq
  change (evaluate (D.flag (f t.2)) (D.scale*t.1^M.m)).det ≠ 0 ∧ _ at hv
  have hf := cyclic_factor M hy.1 hy.2.2 (ha ht)
  dsimp only
  rw [show B (f t.2) = _ from rfl,eval_shear,mul_pow,hδ,det_mul]
  refine ⟨mul_ne_zero (nonsingular_erase M hy.1 hy.2.2 hz) hv.1,fun i => ?_⟩
  rw [←mul_assoc,hf,smul_mul_assoc,step_scalar (pow_ne_zero _ hz)]
  have hs := mul_steps ((M.P t.1)⁻¹ * U (powerMap M.m t)) hv.2 i
  dsimp only [powerMap] at hs hK
  have hx := hh.1 hq
  dsimp only [powerMap] at hx
  dsimp only [powerMap]
  rw [hs,hx,Normal.singular]
  simp only [cyclicFrame,cyclicGauge,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hK)]
  rfl

end
end ZilberPink.Fuchsian.BoundaryFamily
