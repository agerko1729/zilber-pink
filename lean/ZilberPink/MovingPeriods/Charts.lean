import ZilberPink.CompactPeriodImage
import ZilberPink.EmbeddingChart
import ZilberPink.FlagJets.Monodromy
import ZilberPink.GradingEquations
import ZilberPink.PointBounds.Monodromy
import ZilberPink.RestrictedJetKernel
import ZilberPink.SeparatedSlice
import ZilberPink.SliceBranches

namespace ZilberPink.Coordinates.Variation

open HodgeSum Set Module LowerGauge Filter
open scoped Topology Matrix.Norms.Elementwise
open private congruentBlocks congruent_iff congruent_rational congruent_closed
  from ZilberPink.FlagJets.Monodromy
open private exists_tests bracket analytic_derivative bracket_one kernel_bound bracket_grade
  from ZilberPink.GradingEquations

noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "H" => lieSpace (V.rational_algebraicMonodromy z)
local notation "gr" => grade V.weight V.label
variable {C D R : Mat r}

private theorem congruent_lower (hC : Polarized V.weight V.label (V.Q z) C)
    (hD : Polarized V.weight V.label (V.Q z) D) (hc : gr C ∈ G) (hd : gr D - gr C ∈ H)
    (hr : R.det ≠ 0) (hl : ∀ i j, V.label j ≤ V.label i → R i j = (1 : Mat r) i j)
    (he : ∀ p, step V.label (C * R) p = step V.label D p) :
    gr (C * R) - gr C ∈ H := by
  let A := block C C
  let U := block (1 : Mat r) R
  let b := Fin.append V.label V.label
  let L := congruentBlocks (B := B) V z
  have ha := hC.block hC
  have hu : U.det ≠ 0 := by simpa [U, block_det] using hr
  have hl' : ∀ i j, b j ≤ b i → U i j = (1 : Mat (r+r)) i j := by
    intro i j
    rw [← block_one (r := r) (s := r) (R := ℂ)]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [b, U, block_ll, block_lr, block_rl, block_rr, Fin.append_left, Fin.append_right]
    all_goals first | exact fun _ => True.intro | exact hl _ _
  have hg : grade V.weight b A ∈ L := by
    rw [show grade V.weight b A = block (gr C) (gr C) from Legendre.CM.grade_block _ _ _ hC.basis hC.basis]
    exact (congruent_iff V z _ _).mpr ⟨hc, by simp⟩
  have hg' : grade V.weight b (block C D) ∈ L := by
    rw [Legendre.CM.grade_block _ _ _ hC.basis hD.basis]
    exact (congruent_iff V z _ _).mpr ⟨hc, hd⟩
  have ht {T : Mat (r+r)} (hT : T.det ≠ 0) (h : grade V.weight b T ∈ L) :
      hodgeTorus V.weight b T ⊆ normalizer L :=
    (torus_le_pointGroup _ _ _).trans
      (GradingLie.point_normalizes hT (congruent_rational V z) (congruent_closed V z) h)
  have hau : A * U = block C (C * R) := by rw [show A = block C C from rfl, show U = block 1 R from rfl, block_mul, mul_one]
  have hu' := isUnit_iff_ne_zero.mpr hu
  have hh : A * U⁻¹ * A⁻¹ ∈ normalizer L := by
    apply (rational_normalizer (congruent_rational V z)).lower_gauge_mem_of_torus ha
      (ht ha.basis hg) (U.isUnit_nonsing_inv_det hu').ne_zero (inv_lower hu hl')
      (hC.block hD) (ht (hC.block hD).basis hg')
    intro p
    change step b (A * U⁻¹⁻¹) p = step b (block C D) p
    rw [U.nonsing_inv_nonsing_inv hu', hau]
    ext v
    simp only [b, HodgeSum.mem_step, he]
  have ha' := isUnit_iff_ne_zero.mpr (show A.det ≠ 0 from ha.basis)
  have hn := (inv_mem_normalizer hh).2 _ hg
  have hn' : grade V.weight b (A * U) ∈ L := by
    simpa only [grade, Matrix.mul_inv_rev, A.nonsing_inv_nonsing_inv ha',
      U.nonsing_inv_nonsing_inv hu', mul_assoc, A.nonsing_inv_mul_cancel_left _ ha'] using hn
  have hcr : (C * R).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hC.basis hr
  rw [hau, Legendre.CM.grade_block _ _ _ hC.basis hcr] at hn'
  exact ((congruent_iff V z _ _).mp hn').2

theorem moving_leaf_parameters (hC : Polarized V.weight V.label (V.Q z) C) (hc : gr C ∈ G) :
    ∃ (d : ℕ) (K : Mat r → Vec d) (P : Vec d → Mat r),
      (d : ℤ) ≤ Filtered.rank (parabolicSpace V.label C) H ∧
      AnalyticAt ℂ K 1 ∧ K 1 = 0 ∧ AnalyticAt ℂ P 0 ∧ P 0 = 1 ∧
      ∀ᶠ R in 𝓝 1, R.det ≠ 0 → (∀ i j, V.label j ≤ V.label i → R i j = (1 : Mat r) i j) →
        ∀ D : Mat r, Polarized V.weight V.label (V.Q z) D → gr D - gr C ∈ H →
          (∀ p, step V.label (C * R) p = step V.label D p) → P (K R) = R := by
  let hG := V.rational_algebraicMonodromy z
  obtain ⟨m,L,hL⟩ := exists_tests hG C V.label
  let g := fun R => L (R - 1, bracket V.weight V.label R * R⁻¹)
  obtain ⟨ha,hd⟩ := analytic_derivative (w := V.weight) (a := V.label) L
  have h₀ : g 1 = 0 := by
    simp only [g, sub_self, bracket_one, zero_mul]
    exact map_zero L
  obtain ⟨K,P,hk,hk₀,hp,hp₀,h⟩ := Jets.exists_kernel_parameters ha
  refine ⟨_,K,P,kernel_bound hG hC.basis _ (fun U hU => (hL _ _).mp ((hd U).symm.trans hU)),
    hk,hk₀,hp,hp₀,?_⟩
  filter_upwards [h] with R ht hr hl D hD hdc he
  apply ht
  change g R = g 1
  rw [h₀]
  apply (hL _ _).mpr
  refine ⟨fun i j hij => sub_eq_zero.mpr (hl i j hij),?_⟩
  rw [bracket_grade R hr]
  exact V.congruent_lower z hC hD hc hdc hr hl he

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter PolarizedQuotient LowerGauge
open scoped Topology Matrix.Norms.Elementwise
open private extend_holomorphic retract retract_val from ZilberPink.DomainRegular

noncomputable section
variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hD : LocallySaturated Γ D)

include hQ hD in
/-- Transfer a parametrization of lower representatives to a quotient embedding chart. -/
theorem separated_parameters (C : D) {x : DomainQuotient Γ D} (hx : project C = x)
    (hs : LocallySeparated (Γ := Γ) univ C.val) (L : EmbeddingChart x k)
    {K : Mat r → Vec d} {P : Vec d → Mat r}
    (hK : AnalyticAt ℂ K 1) (hK₀ : K 1 = 0) (hP : AnalyticAt ℂ P 0) (hP₀ : P 0 = 1) :
    ∃ (q : Vec k → Vec d) (ψ : Vec d → Vec k), AnalyticAt ℂ q (L.coord x) ∧
      AnalyticAt ℂ ψ (q (L.coord x)) ∧ ∀ᶠ R in 𝓝 1, ∀ y : DomainQuotient Γ D,
        R ∈ slicePreimage Γ C.val univ {y.val} → P (K R) = R → L.coord y = ψ (q (L.coord y)) := by
  classical
  subst x
  let B := C.val
  let x := project (Γ := Γ) C
  obtain ⟨U,ho,hU,hi⟩ := hs.exists_open
  let p := fun R => PolarizedQuotient.mk Γ (lowerFrame B R)
  let b := fun y => if he : ∃ R ∈ relativeSlice B (univ : Set (PolarizedQuotient w a Q Γ)) U, p R = y
    then he.choose else 1
  have hb (R : Mat r) (hR : R ∈ relativeSlice B (univ : Set (PolarizedQuotient w a Q Γ)) U) :
      b (p R) = R := by
    have he : ∃ T ∈ relativeSlice B (univ : Set (PolarizedQuotient w a Q Γ)) U, p T = p R := ⟨R,hR,rfl⟩
    simp only [b,dif_pos he]
    have hf : relativeClass B univ U ⟨he.choose,he.choose_spec.1⟩ = relativeClass B univ U ⟨R,hR⟩ :=
      Subtype.ext he.choose_spec.2
    exact congrArg Subtype.val (hi.injective_relativeClass hf)
  let n := sliceCoordinates a B.val
  have hn := analytic_sliceCoordinates a B.property.1
  have hc : n B.val = 1 := sliceCoordinates_self a B.property.1
  have he : ∀ᶠ E in 𝓝 B, b (PolarizedQuotient.mk Γ E) = n E.val := by
    filter_upwards [eventually_relativeSlice (A := univ) hQ (ho.mem_nhds hU)] with E h
    obtain ⟨h₁,h₂⟩ := h (mem_univ _)
    exact (congrArg b h₂.symm).trans (hb _ h₁)
  let v := fun y : DomainQuotient Γ D => K (b y.val)
  have hv : Holomorphic univ x v :=
    ⟨C,rfl,K ∘ n,hK.comp_of_eq hn hc,((continuous_subtype_val.tendsto C).eventually he).mono
      fun _ h _ => congrArg K h.symm⟩
  choose q' hq hq' using fun i => L.factors x L.mem univ _ (hv.component i)
  let q := fun t i => q' i t
  have hqe : ∀ᶠ t in 𝓝 x, q (L.coord t) = v t :=
    (eventually_all.mpr hq').mono fun t h => funext fun i => h i (mem_univ t)
  have hq₀ : q (L.coord x) = 0 :=
    hqe.self_of_nhds.trans ((congrArg K (he.self_of_nhds.trans hc)).trans hK₀)
  have hL := extend_holomorphic x hQ hD univ (L.holomorphic x L.mem)
  obtain ⟨F,hF,hF'⟩ := (frameHolomorphic_iff hQ B).mp hL
  let A := fun t => B.val * P t
  have ha : AnalyticAt ℂ A 0 :=
    ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B.val)).analyticAt _).comp hP
  have ha₀ : A 0 = B.val := by simp only [A,hP₀,mul_one]
  refine ⟨q,F ∘ A,analyticAt_pi_iff.mpr hq,?_,?_⟩
  · rw [hq₀]
    exact hF.comp_of_eq ha ha₀
  rw [nhds_subtype] at hqe
  obtain ⟨W,hW,hw⟩ := mem_comap.mp hqe
  have ht := tendsto_lowerFrame_one B
  have ht' := ((PolarizedQuotient.isOpenQuotientMap Γ hQ).continuous.tendsto B).comp ht
  filter_upwards [ht.eventually hF',ht'.eventually hW,
    ((continuous_subtype_val.tendsto B).comp ht).eventually (ho.mem_nhds hU)] with R hf hw' hu y hy hR
  obtain ⟨hr,hy',_,_⟩ := lowerFrame_spec hy
  change p R = y.val at hy'
  have hru : R ∈ relativeSlice B (univ : Set (PolarizedQuotient w a Q Γ)) U := by
    refine ⟨?_,?_⟩
    · obtain ⟨T,_,heq⟩ := hy
      exact ⟨T,mem_univ _,heq⟩
    · change B.val * R ∈ U
      rw [←hr]
      exact hu
  have hw'' : y.val ∈ W := hy' ▸ (show p R ∈ W from hw')
  have hqy : q (L.coord y) = K R := (hw hw'').trans (congrArg K ((congrArg b hy'.symm).trans (hb R hru)))
  have hf' := hf ⟨y,mem_univ _,hy'.symm⟩
  change F (lowerFrame B R).val = L.coord (retract x (p R)) at hf'
  rw [hr,hy',retract_val] at hf'
  simp only [Function.comp_apply,A,hqy,hR]
  exact hf'.symm

end
end ZilberPink.Coordinates.DomainQuotient

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient LowerGauge
open scoped Topology Matrix.Norms.Elementwise
open private grade_conjugate rank_normalized from ZilberPink.PointBounds.Monodromy
noncomputable section

variable {B : ModelObj} {r n : ℕ} (V : Variation B.M r) {z : B.X}
  {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
local notation "G" => lieSpace (V.rational_genericGroup B.smooth z)
local notation "H" => lieSpace (V.rational_algebraicMonodromy z)
local notation "gr" => grade V.weight V.label
local notation "Fr" => polarizedFrames V.weight V.label (V.Q z)

theorem moving_transported {x : B.X} (γ : Path (B.M.point x) (B.M.point z)) :
    let C := (V.transportedFrame γ).val
    gr C ∈ G ∧ Filtered.rank (parabolicSpace V.label C) H = V.monodromyOrbitRank z := by
  have ha := V.polarized z z (V.covers z)
  have hd : gr (V.H z z) ∈ G :=
    lieSpace_mono (V.markedGroup_rational (V.covers z)) (V.rational_genericGroup B.smooth z)
      (pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_subset_genericGroup z))
      (grade_mem_lie _ _ _ ha.basis)
  have hm := V.lie_algebraicMonodromy_le B.smooth z (V.transported_moving_loss (B := B) z γ).1
  refine ⟨by simpa only [sub_add_cancel] using (G).add_mem hm hd,?_⟩
  obtain ⟨_,T,hT,hs⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
  have hn := (V.rational_algebraicMonodromy z).groupNormalizer_le
    (V.normalMonodromy_smooth B.smooth z (JoinedIn.target_mem hT).1)
  rw [parabolicSpace_eq_of_step_eq hs,rank_normalized _ _ _ ha.basis _ hn]
  rfl

include hQ in
theorem moving_plot_lift (hN : ∀ e ∈ Γ, e.l ∈ normalizer H)
    (C : Fr) (hC : Polarized V.weight V.label (V.Q z) C.val)
    {f : Vec n → B.X} (hf : B.M.Plot f) (he : V.polarizedPeriodMap hg (B.M.point (f 0)) = PolarizedQuotient.mk Γ C) :
    ∃ R : Vec n → Mat r, Tendsto R (𝓝 0) (𝓝 1) ∧
      ∀ᶠ t in 𝓝 0, R t ∈ slicePreimage Γ C univ {V.polarizedPeriodMap hg (B.M.point (f t))} ∧
        ∃ D : Mat r, Polarized V.weight V.label (V.Q z) D ∧ gr D - gr C.val ∈ H ∧
          ∀ p, step V.label (C.val * R t) p = step V.label D p := by
  obtain ⟨F,hF,hh⟩ := V.chosenPeriodMap_plot_lift hg hf
  have hh' : ∀ᶠ t in 𝓝 0, ∃ (E : Fr) (D : Mat r), E.val = F t ∧
      PolarizedQuotient.mk Γ E = V.polarizedPeriodMap hg (B.M.point (f t)) ∧ Polarized V.weight V.label (V.Q z) D ∧
      gr D - gr (V.H z z) ∈ H ∧ ∀ p, step V.label (F t) p = step V.label D p := by
    filter_upwards [hh] with t ht
    obtain ⟨hm,he⟩ := ht
    obtain ⟨x,_,γ,hγ⟩ := hm.2
    have hp := V.polarized_transportedFrame γ
    have hs (p) := (hγ p).trans (V.step_transportedFrame γ p).symm
    refine ⟨⟨F t,hm.1,_,hp,hs⟩,_,rfl,forget_injective Γ ?_,hp,(V.transported_moving_loss (B := B) z γ).1,hs⟩
    rw [V.forget_polarizedPeriodMap,B.M.value_point]
    exact he.symm
  obtain ⟨E,A,hE,hE',hA,ha,hs⟩ := hh'.self_of_nhds
  obtain ⟨e,he',hc⟩ := (mk_eq_iff Γ E C).mp (hE'.trans he)
  rw [hE] at hc
  have her : e.l.map (starRingEnd ℂ) = e.l := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat i j
    simp [← hq]
  have hga : gr C.val = e.l * gr A * e.l⁻¹ :=
    grade_conjugate hA hC e.det_left_ne_zero her (fun p => by rw [←hs p,←hc p])
  let U := e.l * F 0
  have hu : IsUnit U.det := by
    rw [show U = e.l * F 0 from rfl,Matrix.det_mul,←hE]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero e.det_left_ne_zero E.property.1)
  have hs' (p) : step V.label C.val p = step V.label U p :=
    (hc p).trans (columnSpace_mul _ _ _).symm
  let T := fun t => e.l * F t * U⁻¹ * C.val
  have h₀ : T 0 = C.val := by change U * U⁻¹ * C.val = _; rw [U.mul_nonsing_inv hu,one_mul]
  let L := LinearMap.toContinuousLinearMap ((LinearMap.mulRight ℂ C.val).comp
    ((LinearMap.mulRight ℂ U⁻¹).comp (LinearMap.mulLeft ℂ e.l)))
  have hT : ContinuousAt T 0 := L.continuous.continuousAt.comp hF.continuousAt
  have ht : Tendsto T (𝓝 0) (𝓝 C.val) := h₀ ▸ hT.tendsto
  let R := sliceCoordinates V.label C.val ∘ T
  have hr : Tendsto R (𝓝 0) (𝓝 1) := by
    rw [←sliceCoordinates_self V.label hC.basis]
    exact (analytic_sliceCoordinates V.label hC.basis).continuousAt.tendsto.comp ht
  refine ⟨R,hr,?_⟩
  filter_upwards [hh',ht.eventually (eventually_sliceCoordinates V.label hC.basis)] with t ht hR
  obtain ⟨E',D,he₁,he₂,hD,hd,hf'⟩ := ht
  have htip (p) : step V.label (C.val * R t) p = step V.label (e.l * F t) p := by
    refine (hR.2.2 p).trans ((step_mul_congr (e.l * F t * U⁻¹) (hs' p)).trans ?_)
    rw [mul_assoc,U.nonsing_inv_mul hu,mul_one]
  have hb : Polarized V.weight V.label (V.Q z) (e.l * D) :=
    hD.of_rational_isometry hC e (hQ e he')
  refine ⟨mem_slicePreimage_of_transport hQ (show PolarizedQuotient.mk Γ E' ∈ {_} from he₂) he' hR.1 hR.2.1 ?_,
    _,hb,?_,fun p => (htip p).trans (step_mul_congr e.l (hf' p))⟩
  · intro p
    rw [he₁]
    exact (htip p).trans (columnSpace_mul _ _ _)
  have hda : gr D - gr A ∈ H := by
    simpa only [sub_sub_sub_cancel_right] using (H).sub_mem hd ha
  have hgd : gr (e.l * D) = e.l * gr D * e.l⁻¹ :=
    grade_conjugate hD hb e.det_left_ne_zero her (fun p => (columnSpace_mul _ _ _).symm)
  rw [hgd,hga,←sub_mul,←mul_sub]
  exact (hN e he').2 _ hda

end
end ZilberPink.Coordinates.Variation
