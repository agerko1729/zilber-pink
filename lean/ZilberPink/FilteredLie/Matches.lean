import ZilberPink.FilteredLie.Conics
import ZilberPink.FilteredLie.Fibers
import ZilberPink.Recenter.Joint

/-!
# Transport of rational matches and joint point Lie algebras
-/

/-!
## Algebraicity of a ramified rational correspondence
-/

namespace ZilberPink.Fuchsian.SpinSquare.Plane
open Set Filter Coordinates AffineLine PlaneVariation MvPolynomial
open scoped Topology
noncomputable section
variable {P Q : Finset ℂ}

private theorem arc_equation {S : Set (Subvariety (Pair P Q))} (hc : S.Countable)
    (hn : whole (Pair P Q) ∉ S) {a g : ℂ → ℂ} (hz : AnalyticAt ℂ a 0) (ha : AnalyticAt ℂ g 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, coords z = ![a t,g t]) :
    ∃ p : Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, eval ![a t,g t] p = 0 := by
  classical
  letI : Countable S := hc.to_subtype
  have hh (i : S) : ∃ q : Poly, q ≠ 0 ∧ (i.val : Set (Pair P Q)) ⊆ zeros q := by
    obtain ⟨y,hy⟩ : ∃ y, y ∉ (i.val : Set (Pair P Q)) := by
      by_contra! he
      have hi : i.val = whole (Pair P Q) := SetLike.ext' (eq_univ_of_forall he)
      exact hn (hi ▸ i.property)
    obtain ⟨q,hq,hne⟩ := separate i.val.isClosed hy
    exact ⟨q,fun h₀ => hne (by simp [zeros,h₀]),hq⟩
  choose p hp he using hh
  let values := fun t => ![a t,g t]
  have hv : AnalyticAt ℂ values 0 := by
    refine analyticAt_pi_iff.mpr ?_
    intro i
    fin_cases i
    · exact hz
    exact ha
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (hv.eventually_analyticAt.and h)
  let W := Metric.ball (0:ℂ) r
  let f := fun i t => eval (values t) (p i)
  have hF (i : S) : AnalyticOnNhd ℂ (f i) W := fun t hw =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (ht hw).1) (p i)
  have ho : IsOpen W := Metric.isOpen_ball
  letI : BaireSpace W := ho.baireSpace
  letI : Nonempty W := ⟨⟨0,Metric.mem_ball_self hr⟩⟩
  let T := fun i => {t : W | f i t = 0}
  have hS (i : S) : IsClosed (T i) := isClosed_eq (continuousOn_iff_continuous_restrict.mp (hF i).continuousOn) continuous_const
  have hu : ⋃ i, T i = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨_,z,hz,hv⟩ := ht t.2
    obtain ⟨C,hC,hy⟩ := mem_iUnion₂.mp hz
    let i : S := ⟨C,hC⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change eval ![a t.val,g t.val] (p i) = 0
    rw [←hv]
    exact he i hy
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed hS hu
  have hb : ∀ᶠ t in 𝓝 a.val, f i t = 0 := by
    rw [← ho.nhdsWithin_eq a.2,← eventually_nhds_subtype_iff W a]
    exact mem_interior_iff_mem_nhds.mp ha
  have hz := (hF i).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected a.2 hb
  exact ⟨p i,hp i,(ho.eventually_mem (Metric.mem_ball_self hr)).mono fun _ hy => hz hy⟩

open FrameConjugate FlagJets.Recenter

theorem conjugate_equation {a b a' b' : ℂ → ℂ} {σ : ℂ ≃+* ℂ}
    (ha : ∀ k, FrameConjugate.Related σ k a a') (hb : ∀ k, FrameConjugate.Related σ k b b')
    {q : Poly} (hq : q ≠ 0) (he : ∀ᶠ t in 𝓝 0, eval ![a t,b t] q = 0) :
    ∃ p : Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, eval ![a' t,b' t] p = 0 := by
  refine ⟨q.map σ.toRingHom,?_,?_⟩
  · intro hh
    apply hq
    ext m
    apply σ.injective
    simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff m) hh
  have hh (p : Poly) (n) : FrameConjugate.Related σ n (fun t => eval ![a t,b t] p)
      (fun t => eval ![a' t,b' t] (p.map σ.toRingHom)) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using (FrameConjugate.Related.const (σ := σ) (n := n) c)
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp =>
      have ht : FrameConjugate.Related σ n (fun t => ![a t,b t] i) (fun t => ![a' t,b' t] i) := by
        fin_cases i
        · exact ha n
        exact hb n
      simpa only [map_mul,map_X,eval_X] using hp.mul ht
  exact (related_zero (hh q)).mp he

end
end ZilberPink.Fuchsian.SpinSquare.Plane

/-!
## Algebraicity of correspondences of local ternary periods

Matching two local factors by a rational similarity gives a
Hodge tensor on the ambient product. At a maximal group this
would fix a varying high line on a neighborhood.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.BlockRay
open AffineLine PlaneVariation Fuchsian.SpinSquare Matrix Set Filter
open scoped Topology
noncomputable section
variable {r : ℕ} (X Y : BlockRay r) {R : RationalChange 3}

private theorem no_constant : ∀ᶠ t in 𝓝 0, ∀ v : Vec 3, v ≠ 0 →
    ¬ ∀ᶠ s in 𝓝 t, ∀ w ∈ X.top s, ∃ c : ℂ, w = c • v := by
  filter_upwards [X.near_scalar] with t ht v hv h
  let A : Mat 3 := fun i => ![v i,0,0]
  have hA : A.mulVec v = v 0 • v := by
    ext i
    simp [A,mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
  have hm : ∀ᶠ s in 𝓝[≠] t, MapsTo A.mulVec (X.top s) (X.top s) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs w hw
    obtain ⟨c,hc⟩ := hs w hw
    rw [hc,mulVec_smul,hA,smul_comm,←hc]
    exact FiniteMonodromy.columns_smul hw _
  obtain ⟨b,hb⟩ := ht A hm.frequently
  have hz : b = 0 := by simpa [A] using (congrArg (fun B : Mat 3 => B 1 1) hb).symm
  rw [hz,zero_smul] at hb
  exact hv (funext fun i => congrArg (fun B : Mat 3 => B i 0) hb)

private def fullMap (R : RationalChange 3) : Mat r := Y.proj.sectionMap * R.l * X.proj.q

private theorem full_fixed (R : RationalChange 3) (σ : ℂ ≃+* ℂ) :
    (fullMap X Y R).map σ = fullMap X Y R := by
  have hr : R.l.map σ = R.l := by
    ext i j
    obtain ⟨q,hq⟩ := R.l_rat i j
    simp [←hq]
  simp only [fullMap,Matrix.map_mul,hr, Y.proj.rational_section,X.proj.rational_q]

private theorem compress (R : RationalChange 3) :
    Y.proj.q * fullMap X Y R * X.proj.sectionMap = R.l := by
  rw [fullMap,←Matrix.mul_assoc,←Matrix.mul_assoc,Y.proj.right_inv,Matrix.one_mul,
    Matrix.mul_assoc,X.proj.right_inv,Matrix.mul_one]

theorem equation_of_match {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hz : a 0 = 0) (hz' : b 0 = 0) (hR : Cross.Similarity X.frame.Q Y.frame.Q R)
    (hr : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, R.l.mulVec (X.u (a t)) = c • Y.u (b t)) :
    ∃ q : Plane.Poly, q ≠ 0 ∧ ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![a t,b t] q = 0 := by
  let A := (ClosedFamily.plane X.P).product (ClosedFamily.plane Y.P)
  let U := Cross.paired X.V Y.V X.weight Y.weight
  obtain ⟨S,hS,hs,hc⟩ := Permuted.countable_nonmaximal (A := A) U
  apply Plane.arc_equation (P := X.P) (Q := Y.P) hS hs ha hb
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hz'] using hb.continuousAt.tendsto
  have he (X : BlockRay r) : ∀ᶠ s in 𝓝 0, s ∉ X.P := by
    rw [←X.center]
    exact X.P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem X.x)
  filter_upwards [ta.eventually (he X),tb.eventually (he Y),ta.eventually X.marked.eventually_nhds,
    tb.eventually Y.marked,ta.eventually X.no_constant,tb.eventually Y.top_iff,
    ta.eventually (X.conic.analytic.continuousAt.eventually_ne X.conic.nonzero),
    tb.eventually (Y.conic.analytic.continuousAt.eventually_ne Y.conic.nonzero),hr]
    with t hP hQ hX hY hn htop hx hy hh
  let z : Plane.Pair X.P Y.P := ⟨line X.P (a t), line Y.P (b t)⟩
  refine ⟨z,hc z ?_,by simp only [z,Plane.coords,coord_line hP,coord_line hQ]⟩
  intro hmax
  have h := hX.self_of_nhds
  obtain ⟨c,hc⟩ := hh
  have hm := hR.torus h.2.1 hY.2.1 X.frame.shape Y.frame.shape hx h.2.2.2.2
    (hc.symm ▸ FiniteMonodromy.columns_smul hY.2.2.2.2 c)
  have hw : WeightZeroMap (fullMap X Y R) X.V.label (X.V.H X.x z.fst) Y.V.label (Y.V.H Y.x z.snd) := by
    intro s hs
    have hj : R.l * torusOperator 0 X.frame.label (X.H (a t)) s =
        torusOperator 0 Y.frame.label (Y.H (b t)) s * R.l := by
      rw [←hm,RationalChange.act,mul_assoc,R.vl,mul_one]
    unfold fullMap
    rw [Matrix.mul_assoc,h.2.2.1 s hs,Matrix.mul_assoc,←Matrix.mul_assoc R.l,hj]
    simp only [←Matrix.mul_assoc,hY.2.2.2.1 s hs,z]
  have hp := Cross.pair_germ X.V Y.V X.weight Y.weight h.1 hY.1 hmax (full_fixed X Y R) hw
  let v := R.v.mulVec (Y.u (b t))
  have hv : v ≠ 0 := fun hv => hy (by
    simpa only [v,mulVec_mulVec,R.lv,one_mulVec,mulVec_zero] using congrArg R.l.mulVec hv)
  apply hn v hv
  filter_upwards [hX,(line_curve X.P).near hP hp] with s hx hs w hw
  have ha := (X.V.polarized _ _ hx.1).basis
  have hb := (Y.V.polarized _ _ hY.1).basis
  have h₁ := hx.2.2.2.1.maps_step hx.2.1.basis ha 1 hw
  have h₂ := hs.2.maps_step ha hb 1 h₁
  have h₃ := hY.2.2.1.maps_step hb hY.2.1.basis 1 h₂
  rw [mulVec_mulVec,mulVec_mulVec,compress] at h₃
  obtain ⟨d,hd⟩ := (htop _).mp h₃
  exact ⟨d,by simpa only [mulVec_mulVec,R.vl,one_mulVec,mulVec_smul] using congrArg R.v.mulVec hd⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter.BlockRay

/-!
## Transporting rational matches of two period lines

The inverse direction of each comparison matrix is used in
the Taylor coefficient identity. The matrix in the target
markings is consequently T⁻¹ R S.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.BlockRay
open AffineLine PlaneVariation Fuchsian.SpinSquare Rotation Matrix Filter FrameConjugate
open private proportional from ZilberPink.Recenter.Correspondences
open scoped Topology
noncomputable section
variable {r : ℕ} {X Y X' Y' : BlockRay r} {σ : ℂ ≃+* ℂ} {R : RationalChange 3} {S T : Mat 3}

private theorem top_image {E : Mat 3} {a b : ℂ → ℂ} (ha : Tendsto a (𝓝 0) (𝓝 0)) (hb : Tendsto b (𝓝 0) (𝓝 0))
    (he : E.det ≠ 0) (hr : Carries E (X.u ∘ a) (Y.u ∘ b)) :
    ∀ᶠ t in 𝓝 0, E.mulVec '' X.top (a t) = Y.top (b t) := by
  filter_upwards [ha.eventually X.top_iff,hb.eventually Y.top_iff,hr,
    ha.eventually (X.conic.analytic.continuousAt.eventually_ne X.conic.nonzero),
    hb.eventually (Y.conic.analytic.continuousAt.eventually_ne Y.conic.nonzero)] with t hx hy ht hX hY
  obtain ⟨c,hc⟩ := proportional hY ht
  change E.mulVec (X.u (a t)) = c • Y.u (b t) at hc
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact hX (by simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he),
      one_mulVec,mulVec_zero] using congrArg E⁻¹.mulVec hc)
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨d,rfl⟩ := (hx v).mp hv
    exact (hy _).mpr ⟨d*c,by rw [mulVec_smul,hc,smul_smul]⟩
  intro v hv
  obtain ⟨d,rfl⟩ := (hy v).mp hv
  exact ⟨_,(hx _).mpr ⟨d/c,rfl⟩,by rw [mulVec_smul,hc,smul_smul,div_mul_cancel₀ _ hn]⟩

theorem matched_graph (hV : Comparison X X' σ S) (hW : Comparison Y Y' σ T)
    (hR : Cross.Similarity X.frame.Q Y.frame.Q R)
    (he : R.l.mulVec '' piece X.frame.label X.frame.H 1 = piece Y.frame.label Y.frame.H 1) :
    let E := T⁻¹ * (R.l * S)
    E.det ≠ 0 ∧ ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧ a 0 = 0 ∧ b 0 = 0 ∧
      (¬ ∀ᶠ t in 𝓝 0, a t = a 0) ∧
      (∃ q : Plane.Poly, q ≠ 0 ∧ ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![a t,b t] q = 0) ∧
      ∀ᶠ t in 𝓝 0, E.mulVec '' X'.top (a t) = Y'.top (b t) := by
  let E := T⁻¹ * (R.l * S)
  have hd : E.det ≠ 0 := by
    rw [show E = T⁻¹ * (R.l * S) from rfl,det_mul,det_mul]
    exact mul_ne_zero (T.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hW.det)).ne_zero
      (mul_ne_zero R.det_left_ne_zero hV.det)
  obtain ⟨J⟩ := exists_indices Y.frame.polarized Y.frame.shape
  have h₀ : R.l.mulVec (X.u 0) ∈ piece Y.frame.label Y.frame.H 1 := he ▸ Set.mem_image_of_mem _ X.conic.high
  have hσ : R.l.map σ = R.l := by
    ext i j
    obtain ⟨q,hq⟩ := R.l_rat i j
    change σ (R.l i j) = R.l i j
    rw [←hq,map_ratCast]
  have hh := hV.jets.action R.l
  rw [hσ] at hh
  obtain ⟨n,b,b',hn,hr,hz,hz',hm,hk⟩ :=
    conjugate_moving_lines J Y.frame.polarized (X.conic.transport hR h₀) Y.conic hh hW.jets hW.det
  let a := fun t : ℂ => t^n
  have ha (k) : Related σ k a a := Related.id.pow _
  have hza : a 0 = 0 := zero_pow hn.ne'
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [hza] using (ha 0).first.continuousAt.tendsto
  have tb' : Tendsto b' (𝓝 0) (𝓝 0) := by simpa only [hz'] using (hr 0).second.continuousAt.tendsto
  obtain ⟨q,hq,heq⟩ := X.equation_of_match Y (ha 0).first (hr 0).first hza hz hR hm
  have hc : Carries E (X'.u ∘ a) (Y'.u ∘ b') := by
    simpa only [E,a,Carries,Function.comp_apply,mulVec_mulVec,mul_assoc] using hk
  have hn' : ¬ ∀ᶠ t in 𝓝 0, a t = a 0 := by
    intro h
    obtain ⟨t,he,ht⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))).and
      (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
    exact pow_ne_zero _ ht (he.trans hza)
  exact ⟨hd,a,b',(ha 0).first,(hr 0).second,hza,hz',hn',
    Plane.conjugate_equation ha hr hq heq,top_image ta tb' hd hc⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter.BlockRay

/-!
## Projective rationality at conjugate fibers
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.BlockRay
open AffineLine PlaneVariation Fuchsian.SpinSquare Matrix Filter Descent
open scoped Topology
noncomputable section
variable {r : ℕ} {X Y X' Y' : BlockRay r} {σ : ℂ ≃+* ℂ} {R : RationalChange 3} {S T : Mat 3}

/-- A rational similarity of the two source Hodge structures transports
to a rational matrix up to a nonzero scalar. All automorphisms of the
complex numbers are allowed in the comparison of Taylor coefficients. -/
theorem Comparison.rational_match (hV : Comparison X X' σ S) (hW : Comparison Y Y' σ T)
    (hR : Cross.Similarity X.frame.Q Y.frame.Q R)
    (he : R.l.mulVec '' piece X.frame.label X.frame.H 1 = piece Y.frame.label Y.frame.H 1) :
    ∃ (K : RationalChange 3) (c : ℂ), c ≠ 0 ∧ T⁻¹ * (R.l * S) = c • K.l := by
  obtain ⟨hd,a,b,ha,hb,hx,hy,hn,⟨q,hq,hp⟩,hf⟩ := matched_graph hV hW hR he
  obtain ⟨K,c,hc⟩ := projectively_rational_of_graph X' Y' ha hb hn hx hy hq hp hd hf
  refine ⟨K,c,?_,hc⟩
  intro hz
  rw [hc,hz,zero_smul] at hd
  exact hd (det_eq_zero_of_row_eq_zero 0 fun _ => rfl)

private theorem change_map (R : RationalChange 3) (τ : ℂ ≃+* ℂ) : R.l.map τ = R.l := by
  ext i j
  obtain ⟨q,hq⟩ := R.l_rat i j
  change τ (R.l i j) = R.l i j
  rw [←hq,map_ratCast]

/-- Ratios between a comparison and any of its conjugates preserve
every original match, projectively. -/
theorem Comparison.commutes_projectively (hV : Comparison X X' σ S) (hW : Comparison Y Y' σ T)
    (hR : Cross.Similarity X.frame.Q Y.frame.Q R)
    (he : R.l.mulVec '' piece X.frame.label X.frame.H 1 = piece Y.frame.label Y.frame.H 1)
    (τ : ℂ ≃+* ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ (T * T⁻¹.map τ) * R.l = c • (R.l * (S * S⁻¹.map τ)) := by
  obtain ⟨K,c,hc,h⟩ := hV.rational_match hW hR he
  let L := T⁻¹ * (R.l * S)
  have hl : L.map τ = (τ c / c) • L := by
    rw [show L = c • K.l from h,smul_smul,div_mul_cancel₀ _ hc]
    ext i j
    change τ (c * K.l i j) = τ c * K.l i j
    have hk : τ (K.l i j) = K.l i j := congrArg (fun M : Mat 3 => M i j) (change_map K τ)
    rw [map_mul,hk]
  have hu : S.map τ * S⁻¹.map τ = 1 := by
    rw [←mul_map_equiv,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV.det)]
    exact map_one τ.toRingHom.mapMatrix
  refine ⟨τ c / c,div_ne_zero ((map_ne_zero τ).mpr hc) hc,?_⟩
  calc
    _ = T * L.map τ * S⁻¹.map τ := by
      unfold L
      rw [mul_map_equiv,mul_map_equiv,change_map]
      simp only [mul_assoc,hu,mul_one]
    _ = _ := by
      rw [hl,mul_smul_comm,smul_mul_assoc]
      unfold L
      rw [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hW.det),mul_assoc]

/-- At rank zero, choose a rational rotation of nonzero trace.
Taking the trace eliminates the scalar ambiguity. -/
theorem Comparison.centralizes (h : Comparison X X' σ S) (τ : ℂ ≃+* ℂ)
    (hr : X.frame.rank = 0) : ∀ M ∈ Joint.L X.frame.polarized, Commute (S * S⁻¹.map τ) M := by
  obtain ⟨R,hR,hp,ht,hg⟩ := rotation_witness X.frame.polarized X.frame.shape hr
  obtain ⟨c,_,hc⟩ := h.commutes_projectively h hR hp τ
  let D := S * S⁻¹.map τ
  have hd : IsUnit D.det := by
    rw [show D = S * S⁻¹.map τ from rfl,det_mul]
    exact (isUnit_iff_ne_zero.mpr h.det).mul (isUnit_iff_ne_zero.mpr
      (det_map_equiv (σ := τ) (S.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.det)).ne_zero))
  change D * R.l = c • (R.l * D) at hc
  have he : c = 1 := by
    have hh : (D * R.l * D⁻¹).trace = R.l.trace := by
      rw [trace_mul_comm,nonsing_inv_mul_cancel_left _ _ hd]
    rw [hc,smul_mul_assoc,mul_assoc,mul_nonsing_inv _ hd,mul_one,trace_smul,smul_eq_mul] at hh
    exact mul_right_cancel₀ ht (hh.trans (one_mul _).symm)
  rw [he,one_smul] at hc
  intro M hM
  obtain ⟨b,rfl⟩ := rank_zero_grade_multiple X.frame.polarized X.frame.shape hr hM
  exact (hg D hc).smul_right b

end
end ZilberPink.Coordinates.FlagJets.Recenter.BlockRay

/-!
## Rationality of transported Lie algebras on sums of ternary factors

The source quotients split the Hodge structure. The target list
may have a different indexing. The proof uses only the rational
quotient maps paired with the source quotients.
-/

namespace ZilberPink.Coordinates.Descent
open Fuchsian.SpinSquare Dimension Matrix GradingProjector FlagJets.Recenter
noncomputable section
variable {r : ℕ} {E : Mat r} {H : Submodule ℂ (Mat r)}

theorem rational_of_ratios (hr : RationalSpace H) (hd : E.det ≠ 0)
    (hn : ∀ τ : ℂ ≃+* ℂ, E⁻¹ * E.map τ ∈ normalizer H) :
    RationalSpace (carried E H) := by
  rintro τ _ ⟨X,hX,rfl⟩
  refine ⟨_,(hn τ).2 _ (hr τ X hX),?_⟩
  let D := E⁻¹ * E.map τ
  have he : E * D = E.map τ := mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)
  have hi : D⁻¹ * E⁻¹ = (E⁻¹).map τ := by
    rw [←Matrix.mul_inv_rev,he]
    exact (EndHodge.map_inv τ.toRingHom hd).symm
  change E * (D * X.map τ * D⁻¹) * E⁻¹ = (E * X * E⁻¹).map τ
  rw [mul_map_equiv,mul_map_equiv,←hi,←he]
  simp only [mul_assoc]

private theorem quotient_ratio {P P' : MTQuotient r 3} {S : Mat 3} (hd : E.det ≠ 0) (hs : S.det ≠ 0)
    (hq : P'.q * E = S⁻¹ * P.q) (τ : ℂ ≃+* ℂ) :
    P.q * (E⁻¹ * E.map τ) = (S * S⁻¹.map τ) * P.q := by
  have he : P.q * E⁻¹ = S * P'.q := by
    calc
      _ = S * (S⁻¹ * P.q) * E⁻¹ := by rw [←Matrix.mul_assoc S, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),Matrix.one_mul]
      _ = _ := by rw [←hq,Matrix.mul_assoc,Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one]
  have hm : P'.q * E.map τ = S⁻¹.map τ * P.q := by
    simpa only [Matrix.map_mul, P.rational_q, P'.rational_q] using congrArg (fun M : Matrix (Fin 3) (Fin r) ℂ => M.map τ) hq
  rw [←Matrix.mul_assoc,he,Matrix.mul_assoc,hm,Matrix.mul_assoc]

variable {ι : Type} [Fintype ι] {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}
    {X Y : ι → BlockRay r} {P P' : ι → MTQuotient r 3} {S : ι → Mat 3} {σ : ℂ ≃+* ℂ}

/-- Including rank-zero blocks is essential. They can have
relations in the joint Lie algebra even when their point orbit ranks vanish. -/
theorem rational_of_compared_blocks (hB : Polarized 0 a Q B) (hd : E.det ≠ 0)
    (h : Splits (fun i => (X i).frame) P a B)
    (hc : ∀ i, (X i).Comparison (Y i) σ (S i))
    (hq : ∀ i, (P' i).q * E = (S i)⁻¹ * (P i).q) :
    RationalSpace (carried E (Joint.L hB)) := by
  apply rational_of_ratios (GradingLie.rational_lie _) hd
  intro τ
  let D := E⁻¹ * E.map τ
  have ht (i) : (P i).q * D = (S i * (S i)⁻¹.map τ) * (P i).q :=
    quotient_ratio hd (hc i).det (hq i) τ
  have he (i) := (P i).l_eq (ht i)
  have hD : D.det ≠ 0 := by
    rw [show D = E⁻¹ * E.map τ from rfl,det_mul]
    exact mul_ne_zero (E.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero (det_map_equiv hd)
  refine h.normalizes hB hD (fun i => ?_) (fun i hr => ?_) (fun i hr => ?_) ?_
  · change (P i).q * D = (P i).l D * (P i).q
    rw [he,ht]
  · rw [he]
    exact point_normalizes _ hr ((hc i).similitude τ)
  · rw [he]
    exact (hc i).centralizes τ hr
  intro i j _ e hR hE
  rw [he,he]
  exact (hc i).commutes_projectively (hc j) hR hE τ

end
end ZilberPink.Coordinates.Descent
