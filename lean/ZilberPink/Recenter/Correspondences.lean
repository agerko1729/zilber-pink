import ZilberPink.SpinSweepPrincipal
import ZilberPink.CMMatchRank
import ZilberPink.BKUReturnProduct
import ZilberPink.BKUHeckeField
import ZilberPink.Recenter.Conic
import ZilberPink.SpinDimensionDefs

/-!
# Rational correspondences and arithmetic conjugation
-/

/-!
## Persistence of rational matches on the arithmetic orbit

When all special subvarieties are arithmetic, nearby conjugates
have exactly the same point group in one common marking. For a
pair of moving ternary systems this transports all rational
matches of their highest lines on a single neighborhood.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal HodgeSum Fuchsian.SpinSquare Set
noncomputable section

variable {B : ModelObj} {r : ℕ}

private theorem envelope_conjugate (hb : B.M.StableOverAlgebraics) (σ : ArithmeticAut) (x : B.X) :
    hb.envelope (ZilberPink.point (hb.act σ x)) = hb.envelope (ZilberPink.point x) := by
  have h (τ : ArithmeticAut) (z : B.X) :
      hb.envelope (ZilberPink.point (hb.act τ z)) ≤ hb.envelope (ZilberPink.point z) := by
    apply hb.envelope_le (hb.envelope_defined _)
    exact singleton_subset_iff.mpr (hb.mapsTo_envelope _ τ (hb.le_envelope _ (mem_singleton z)))
  refine le_antisymm (h σ x) ?_
  simpa only [hb.act_symm, (hb.act σ).symm_apply_apply] using h σ.symm (hb.act σ x)

/-- Both points attain the maximal group dimension on the *same*
arithmetic envelope. Inclusion in a marking then gives equality. -/
theorem persistent_group (hb : B.M.StableOverAlgebraics)
    (V : Variation B.M r) (ha : V.ArithmeticSpecials (B := B)) (x : B.X) :
    B.M.Near x (fun y => (∃ σ, y = hb.act σ x) →
      y ∈ V.patch x ∧ V.markedGroup x y = V.markedGroup x x) := by
  have h (z : B.X) : V.dimPointLie z = V.data.g (hb.envelope (ZilberPink.point z)) :=
    V.group_of_max_orbit_smooth B.smooth (hb.le_envelope _ (mem_singleton z))
      ((Variation.arithmeticSpecials_iff_point_envelope (B := B) hb).mp ha z)
  have hn := V.near_markedGroup_of_max_smooth B.smooth (V.covers x) (h x)
  refine hn.mono fun y hy ⟨σ, he⟩ => ?_
  obtain ⟨hp, hs⟩ := hy (he.symm ▸ hb.mapsTo_envelope _ σ (hb.le_envelope _ (mem_singleton x)))
  have hd : V.dimPointLie y = V.dimPointLie x := by
    rw [h y, h x, he, envelope_conjugate (B := B)]
  have hl : V.chartLieSpace hp = V.chartLieSpace (V.covers x) :=
    Submodule.eq_of_le_of_finrank_eq (lieSpace_mono _ _ hs)
      ((V.chart_finrank hp).symm.trans (hd.trans (V.chart_finrank (V.covers x))))
  exact ⟨hp, Subset.antisymm hs
    ((V.markedGroup_rational hp).pointGroup_subset_of_lie (V.polarized _ _ (V.covers x)).basis hl.ge)⟩

theorem persistent_pieces_of_specials (hb : B.M.StableOverAlgebraics) (V : Variation B.M r)
    (ha : V.ArithmeticSpecials (B := B)) (x : B.X) (hr : V.pointOrbitRank x = 0) :
    B.M.Near x (fun y => (∃ σ, y = hb.act σ x) →
      ∀ q, piece V.label (V.H x y) q = piece V.label (V.H x x) q) := by
  have hn := persistent_group (B := B) hb V ha x
  have hi := V.covers x
  have ho := V.near_real_orbit_of_subset B.smooth hi (V.markedGroup_rational hi) Subset.rfl
  refine (hn.and ho).mono fun y ⟨hy, ho⟩ hc q => ?_
  obtain ⟨hp, he⟩ := hy hc
  obtain ⟨_, T, hT, hf⟩ := ho he.subset
  have hz := (V.polarized x x hi).step_eq_of_rank_zero hr (JoinedIn.target_mem hT).1
  ext v
  rw [(V.polarized x y hp).piece_iff_steps, (V.polarized x x hi).piece_iff_steps,
    hf, hf, hz, hz]

private theorem transfer_high {a b : Fin 3 → ℤ} {Q S : Square 3 ℚ} {U T U' T' : Mat 3}
    (hU : Polarized 0 a Q U) (hT : Polarized 0 b S T)
    (hU' : Polarized 0 a Q U') (hT' : Polarized 0 b S T')
    (ha : Shape a) (hb : Shape b)
    (hg : pointGroup 0 (Fin.append a b) (block U' T') ⊆ pointGroup 0 (Fin.append a b) (block U T))
    {R : RationalChange 3} (hr : Cross.Similarity Q S R)
    (he : R.l.mulVec '' piece a U 1 = piece b T 1) :
    R.l.mulVec '' piece a U' 1 = piece b T' 1 := by
  obtain ⟨v, hv, hn⟩ := Joint.exists_high hU ha
  have hh : (MTQuotient.ofChange R).Compatible 0 a U b T := by
    intro z _
    change R.l * torusOperator 0 a U z = torusOperator 0 b T z * R.l
    rw [← hr.torus hU hT ha hb hn hv (he ▸ mem_image_of_mem _ hv),
      RationalChange.act, mul_assoc, R.vl, mul_one]
  have hq : WeightZeroMap R.l a U' b T' := by
    intro z hz
    apply hh.intertwines_joint_group hU.basis hT.basis
    apply hg
    rw [← torus_block _ _ _ hU'.basis hT'.basis]
    exact torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (hU'.block hT').basis hz)
  exact hq.piece_image R.det_left_ne_zero hU'.basis hT'.basis 1

variable {d : ℕ} {p : PrimeChart.Pol d}
    (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V W : Variation (obj p hp).M 3)

theorem persistent_pieces (x : (obj p hp).X) (hr : V.pointOrbitRank x = 0) :
    (obj p hp).M.Near x (fun y => (∃ σ, y = (stable p ha hp).act σ x) →
      ∀ q, piece V.label (V.H x y) q = piece V.label (V.H x x) q) :=
  persistent_pieces_of_specials (B := obj p hp) (stable p ha hp) V
    (arithmetic_specials_low_rank hp ha V le_rfl) x hr

/-- A single neighborhood works simultaneously for all rational
similarities. Both fibers are expressed in the marking at x. -/
theorem persistent_matches (hv : V.weight = 0) (hw : W.weight = 0)
    (hm : 0 < V.data.p (whole (obj p hp).X)) (hn : 0 < W.data.p (whole (obj p hp).X)) (x : (obj p hp).X) :
    (obj p hp).M.Near x (fun y => (∃ σ, y = (stable p ha hp).act σ x) →
      ∀ R : RationalChange 3, Cross.Similarity (V.Q x) (W.Q x) R →
        (R.l.mulVec '' piece V.label (V.H x y) 1 = piece W.label (W.H x y) 1 ↔
          R.l.mulVec '' piece V.label (V.H x x) 1 = piece W.label (W.H x x) 1)) := by
  let U := V.directSum W (hv.trans hw.symm)
  have hs : U.ArithmeticSpecials (B := obj p hp) :=
    SpinSweep.principal hp ha ⟨3, V, hv⟩ ⟨3, W, hw⟩ ⟨rfl, hm⟩ ⟨rfl, hn⟩
  refine (persistent_group (B := obj p hp) (stable p ha hp) U hs x).mono fun y hy hc R hR => ?_
  obtain ⟨hi, he⟩ := hy hc
  have hV := V.polarized x x (V.covers x)
  have hW := W.polarized x x (W.covers x)
  have hV' := V.polarized x y hi.1
  have hW' := W.polarized x y hi.2
  rw [hv] at hV hV'
  rw [hw] at hW hW'
  change pointGroup V.weight (Fin.append V.label W.label) (block (V.H x y) (W.H x y)) =
    pointGroup V.weight (Fin.append V.label W.label) (block (V.H x x) (W.H x x)) at he
  rw [hv] at he
  have h₁ := shape_of_adjacent hV (V.adjacent_of_positive_period hm)
  have h₂ := shape_of_adjacent hW (W.adjacent_of_positive_period hn)
  exact ⟨transfer_high hV' hW' hV hW h₁ h₂ he.ge hR, transfer_high hV hW hV' hW' h₁ h₂ he.le hR⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Orbit dimension along conjugate analytic arcs

An arithmetic special locus containing an entire arc germ still
contains the germ with conjugate jets. Only finite Taylor
coefficients are conjugated.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Set Filter FrameConjugate
open scoped Topology
noncomputable section

variable {σ : ArithmeticAut} {d n r : ℕ} {f g : ℂ → ℂ}

theorem related_center_zero (h : Related σ.toRingEquiv 1 f g) (h₀ : f 0 = 0) : g 0 = 0 := by
  simpa [OrbitDescent.Jet.coeff, h₀] using h.coeff (j := 0) (by decide)

private theorem eval_zero {a b : ℂ → Vec d}
    (h : ∀ n i, Related σ.toRingEquiv n (fun t => a t i) (fun t => b t i))
    {q : MvPolynomial (Fin d) ℂ} (hq : ∀ e, IsAlgebraic ℚ (q.coeff e))
    (he : ∀ᶠ t in 𝓝 0, MvPolynomial.eval (a t) q = 0) :
    ∀ᶠ t in 𝓝 0, MvPolynomial.eval (b t) q = 0 := by
  have hh (n) (p : MvPolynomial (Fin d) ℂ) :
      Related σ.toRingEquiv n (fun t => MvPolynomial.eval (a t) p)
        (fun t => MvPolynomial.eval (b t) (p.map σ.toRingHom)) := by
    induction p using MvPolynomial.induction_on with
    | C z => simpa using Related.const (σ := σ.toRingEquiv) (n := n) z
    | add u v hu hv => simpa only [map_add] using hu.add hv
    | mul_X u i hu => simpa using hu.mul (h n i)
  have hq' : q.map σ.toRingHom = q := by
    ext e
    rw [MvPolynomial.coeff_map]
    exact σ.fix (hq e)
  have ha := hh 0 q
  rw [hq'] at ha
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  obtain ⟨m, hm⟩ := ENat.exists_nat_gt hn
  apply hm.not_ge
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha.second).mpr fun i hi => ?_
  have ht := hh m q
  rw [hq'] at ht
  have hv := ht.coeff hi
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha.first).mp
    (le_top.trans_eq (analyticOrderAt_eq_top.mpr he).symm) i hi
  simp only [OrbitDescent.Jet.coeff, hz, zero_div, map_zero] at hv
  exact (div_eq_zero_iff.mp hv).resolve_right (Nat.cast_ne_zero.mpr i.factorial_ne_zero)

variable {B : ModelObj} {j : Fin B.n} {u v : ℂ → B.X}

private theorem transfer_subset {Z : Set B.X} (hZ : Chow.DefinedOverAlgebraics B.M.chow Z)
    (hj : ∀ t, B.M.rep (u t) j ≠ 0 ∧ B.M.rep (v t) j ≠ 0)
    (hs : ∀ n i, Related σ.toRingEquiv n (fun t => B.M.chart j (u t) i) (fun t => B.M.chart j (v t) i))
    (hu : ∀ᶠ t in 𝓝 0, u t ∈ Z) : ∀ᶠ t in 𝓝 0, v t ∈ Z := by
  obtain ⟨F, hF, he⟩ := hZ
  rw [he] at hu ⊢
  have hv (q) (hq : q ∈ F) : ∀ᶠ t in 𝓝 0, MvPolynomial.eval (B.M.rep (v t)) q = 0 := by
    obtain ⟨⟨d, hd⟩, ha⟩ := hF q hq
    have hx := hu.mono fun t ht => (B.M.chart_zero_homogeneous hd (hj t).1).mpr (ht.2 q hq)
    exact (eval_zero hs ha hx).mono fun t ht => (B.M.chart_zero_homogeneous hd (hj t).2).mp ht
  exact ((eventually_all_finset F).mpr hv).mono fun _ ht => ⟨mem_univ _, ht⟩

/-- Arithmetic special subvarieties make orbit-rank upper bounds
invariant along arcs with conjugate Taylor data. -/
theorem rank_transfer (U : Variation B.M r) (hU : U.ArithmeticSpecials (B := B))
    (hj : ∀ t, B.M.rep (u t) j ≠ 0 ∧ B.M.rep (v t) j ≠ 0)
    (hs : ∀ n i, Related σ.toRingEquiv n (fun t => B.M.chart j (u t) i) (fun t => B.M.chart j (v t) i))
    {c : ℤ} (hr : ∀ᶠ t in 𝓝 0, U.pointOrbitRank (u t) ≤ c) :
    ∀ᶠ t in 𝓝 0, U.pointOrbitRank (v t) ≤ c := by
  let S := {Z ∈ U.data.special | U.data.a Z ≤ c}
  have hS : S.Countable := (U.countable_special_smooth B.smooth (U.closedTransported B.smooth)).mono
    (fun _ h => h.1)
  let f := fun t : Vec 1 => t 0
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mp analyticAt_id _
  have ha : B.M.Plot (u ∘ f) := by
    refine ⟨j, .of_forall fun t => (hj _).1, ?_⟩
    exact (analyticAt_pi_iff.mpr fun i => (hs 0 i).first).comp_of_eq hf rfl
  have hm : ∀ᶠ t in 𝓝 0, ∃ Y ∈ S, (u ∘ f) t ∈ (Y : Set B.X) := by
    letI := B.M.t1
    have hb := U.data_bounds B.smooth
    filter_upwards [hf.continuousAt.tendsto.eventually hr] with t ht
    obtain ⟨Y, hY, hle, he⟩ := Data.exists_special hb (ZilberPink.point (u (f t)))
    refine ⟨Y, ⟨hY, ?_⟩, hle rfl⟩
    rw [← hb.domain_eq hle he.symm, U.domain_point]
    exact ht
  obtain ⟨Y, ⟨hY, hle⟩, he⟩ := ReturnLocus.plot_in_one (B := B) ha hS hm
  have ht : Tendsto (fun t : ℂ => (fun _ : Fin 1 => t)) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun _ => continuous_id).tendsto 0
  have hh := transfer_subset (B := B) (hU _ hY) hj hs (ht.eventually he)
  exact hh.mono fun t hx => ((U.domain_isGreatest Y).2 ⟨v t, hx, rfl⟩).trans hle

variable {p : PrimeChart.Pol d} {x y : part p} {N M : ℕ} {f' g' : ℂ → ℂ}

private theorem arc_chart (x : part p) (hf : AnalyticAt ℂ f 0) (he : f 0 = 0) :
    ∀ᶠ t in 𝓝 0, (model p).chart 0 (shift x (arc d N (f t))) =
      Fin.cons 1 ((back p x).val + arc d N (f t)) := by
  have h : ContinuousAt (fun t => MvPolynomial.eval ((back p x).val + arc d N (f t)) p) 0 :=
    p.continuous_eval.continuousAt.comp (continuousAt_const.add
      ((arc_analytic d N 0).comp_of_eq hf he).continuousAt)
  have hn : MvPolynomial.eval ((back p x).val + arc d N (f 0)) p ≠ 0 := by
    rw [he, arc_zero, add_zero]
    exact (back p x).property
  filter_upwards [h.eventually_ne hn] with t ht
  rw [shift, dif_pos ht, chart_into]

private theorem arc_related (hy : σ ∘ (back p x).val = (back p y).val)
    (h : ∀ n, Related σ.toRingEquiv n f f') (hf : f 0 = 0) (i : Fin (d+1)) :
    Related σ.toRingEquiv n (fun t => (model p).chart 0 (shift x (arc d N (f t))) i)
      (fun t => (model p).chart 0 (shift y (arc d N (f' t))) i) := by
  have ht := arc_chart (N := N) x (h n).first hf
  have hu := arc_chart (N := N) y (h n).second (related_center_zero (h 1) hf)
  have he (i : Fin (d+1)) : Related σ.toRingEquiv n
      (fun t => (Fin.cons 1 ((back p x).val + arc d N (f t)) : Vec (d+1)) i)
      (fun t => (Fin.cons 1 ((back p y).val + arc d N (f' t)) : Vec (d+1)) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using Related.const (σ := σ.toRingEquiv) (n := n) 1
    rw [← hy]
    exact (Related.const ((back p x).val j)).add ((h n).pow (exponent d N j))
  exact (he i).congr (ht.mono fun _ h => (congrFun h i).symm) (hu.mono fun _ h => (congrFun h i).symm)

theorem rank_transfer_arcs (hp : p ≠ 0) (U : Variation ((obj p hp).product (obj p hp)).M r)
    (hU : U.ArithmeticSpecials (B := (obj p hp).product (obj p hp)))
    (hy : σ ∘ (back p x).val = (back p y).val)
    (hf : ∀ n, Related σ.toRingEquiv n f f') (hg : ∀ n, Related σ.toRingEquiv n g g')
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) {c : ℤ}
    (h : ∀ᶠ t in 𝓝 0, U.pointOrbitRank ⟨shift x (arc d N (f t)), shift x (arc d M (g t))⟩ ≤ c) :
    ∀ᶠ t in 𝓝 0, U.pointOrbitRank ⟨shift y (arc d N (f' t)), shift y (arc d M (g' t))⟩ ≤ c := by
  let A := model p
  let B := (obj p hp).product (obj p hp)
  let j : Fin B.n := Segre.index (0 : Fin (d+1)) (0 : Fin (d+1))
  have hj (a : B.X) : B.M.rep a j ≠ 0 := by
    change (A.segre A).rep a (Segre.index 0 0) ≠ 0
    rw [A.segre_rep_index A]
    exact mul_ne_zero (nonzero p _) (nonzero p _)
  refine rank_transfer (B := B) (σ := σ) (j := j) U hU (fun _ => ⟨hj _, hj _⟩) ?_ h
  intro n i
  obtain ⟨⟨s, t⟩, rfl⟩ := (finProdFinEquiv (m := d+1) (n := d+1)).surjective i
  have he (a : B.X) : B.M.chart j a (finProdFinEquiv (s, t)) = A.chart 0 a.fst s * A.chart 0 a.snd t := by
    change (A.segre A).chart (Segre.index 0 0) a (Segre.index s t) = _
    rw [A.segre_chart A, Segre.tensor_index]
  apply ((arc_related (n := n) (N := N) hy hf hf₀ s).mul (arc_related (N := M) hy hg hg₀ t)).congr
  · exact .of_forall fun z => (he ⟨shift x (arc d N (f z)), shift x (arc d M (g z))⟩).symm
  exact .of_forall fun z => (he ⟨shift y (arc d N (f' z)), shift y (arc d M (g' z))⟩).symm
end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Transport of rational matches in ternary systems

A drop of joint orbit dimension transfers along conjugate arcs,
including through critical centers. The two highest lines span
their ternary spaces. A countable family of rational rotations or
similarities then gives one rational similarity on the whole germ.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Fuchsian.SpinSquare Matrix Set Filter FrameConjugate
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {u v : ℂ → Vec 3} {Q S : Matrix (Fin 3) (Fin 3) ℚ}

private theorem proportional {x y : Vec 3} (hn : y ≠ 0)
    (h : ∀ i j, x i * y j = x j * y i) : ∃ c : ℂ, x = c • y := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  exact ⟨x j / y j, funext fun i => by
    change x i = x j / y j * y i
    rw [div_mul_eq_mul_div, eq_div_iff hj, h]⟩

theorem SpanningGerm.of_carries (h : SpanningGerm u) (hv : AnalyticAt ℂ v 0)
    (hv₀ : v 0 ≠ 0) {A : Mat 3} (hd : A.det ≠ 0) (hm : Carries A u v) : SpanningGerm v := by
  intro w hw
  have hz : w ᵥ* A = 0 := by
    apply h
    filter_upwards [hm, hw, hv.continuousAt.eventually_ne hv₀] with t ht ht' hn
    obtain ⟨c, hc⟩ := proportional hn ht
    rw [← dotProduct_mulVec, hc, dotProduct_smul, ht', smul_zero]
  have he := congrArg (fun z => z ᵥ* A⁻¹) hz
  simpa only [vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), vecMul_one, zero_vecMul] using he

private abbrev Rot := {R : RationalChange 3 // ¬ ∃ c : ℂ, R.l = c • (1 : Mat 3)}

private theorem rotation_at_drop {a : Fin 3 → ℤ} {B : Mat 3}
    (hB : Polarized 0 a Q B) (hs : Shape a) (hz : Joint.rank hB = 0)
    {x : Vec 3} (hn : x ≠ 0) (hx : x ∈ piece a B 1) :
    ∃ R : Rot, ∃ c : ℂ, R.val.l.mulVec x = c • x := by
  obtain ⟨R, _, _, c, he, hu⟩ := exists_point_rotation hB hs hz hn hx univ_mem
  refine ⟨⟨R, ?_⟩, c, he⟩
  rintro ⟨s, h⟩
  rw [h, smul_mulVec, one_mulVec] at he
  have hh := smul_left_injective ℂ hn he
  have hb : Module.finrank ℂ (Vec 3) ≤ 1 := by
    apply finrank_le_one_iff.mpr
    refine ⟨x, fun w => ?_⟩
    obtain ⟨b, hb⟩ := hu w (by rw [h, smul_mulVec, one_mulVec, hh])
    exact ⟨b, hb.symm⟩
  simp at hb

private theorem not_rot (hu : AnalyticAt ℂ u 0) (hs : SpanningGerm u) (hn : u 0 ≠ 0)
    (R : Rot) : ¬ Carries R.val.l u u := by
  intro h
  have h₁ : Carries 1 u u := .of_forall fun t i j => by simp [mul_comm]
  exact R.property (projective_rigidity hu hu hs (fun hh => hn hh.self_of_nhds) (by simp) h h₁)

private abbrev Similar (Q S : Matrix (Fin 3) (Fin 3) ℚ) := {R : RationalChange 3 // Cross.Similarity Q S R}

private theorem match_germ (hu : AnalyticAt ℂ u 0) (hu' : SpanningGerm u) (hu₀ : u 0 ≠ 0)
    (hv : AnalyticAt ℂ v 0) (hv' : SpanningGerm v) (hv₀ : v 0 ≠ 0)
    (h : ∀ᶠ t in 𝓝 0, (∃ R : Rot, ∃ c : ℂ, R.val.l.mulVec (u t) = c • u t) ∨
      (∃ R : Rot, ∃ c : ℂ, R.val.l.mulVec (v t) = c • v t) ∨
      (∃ R : Similar Q S, ∃ c : ℂ, R.val.l.mulVec (u t) = c • v t)) :
    ∃ R : RationalChange 3, Cross.Similarity Q S R ∧ Carries R.l u v := by
  classical
  let I := Rot ⊕ Rot ⊕ Similar Q S
  let A : I → Mat 3 := Sum.elim (fun R => R.val.l) (Sum.elim (fun R => R.val.l) (fun R => R.val.l))
  let F : I → ℂ → Vec 3 := Sum.elim (fun _ => u) (Sum.elim (fun _ => v) (fun _ => u))
  let G : I → ℂ → Vec 3 := Sum.elim (fun _ => u) (fun _ => v)
  have hh : ∀ᶠ t in 𝓝 0, ∃ i : I, ∃ c : ℂ, (A i).mulVec (F i t) = c • G i t := by
    filter_upwards [h] with t ht
    rcases ht with ⟨R, hR⟩ | ⟨R, hR⟩ | ⟨R, hR⟩
    · exact ⟨.inl R, hR⟩
    · exact ⟨.inr (.inl R), hR⟩
    exact ⟨.inr (.inr R), hR⟩
  suffices ∃ i : I, Carries (A i) (F i) (G i) by
    obtain ⟨R | R | R, he⟩ := this
    · exact (not_rot hu hu' hu₀ R he).elim
    · exact (not_rot hv hv' hv₀ R he).elim
    exact ⟨R, R.property, he⟩
  by_contra! hn
  let minor := fun i a b t => (A i).mulVec (F i t) a * G i t b - (A i).mulVec (F i t) b * G i t a
  have he (i : I) : ∃ a b, ¬ ∀ᶠ t in 𝓝 0, minor i a b t = 0 := by
    by_contra! hbad
    apply hn i
    exact eventually_all.mpr fun a => eventually_all.mpr fun b => (hbad a b).mono fun _ ht => sub_eq_zero.mp ht
  choose a b he using he
  have ha : ∀ᶠ t in 𝓝 0, ∀ i, AnalyticAt ℂ (minor i (a i) (b i)) t := by
    filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt] with t ht ht' i
    have hF : AnalyticAt ℂ (F i) t := by rcases i with _ | _ | _ <;> assumption
    have hG : AnalyticAt ℂ (G i) t := by rcases i with _ | _ <;> assumption
    have hA (k) : AnalyticAt ℂ (fun z => (A i).mulVec (F i z) k) t := by
      unfold mulVec dotProduct
      exact Finset.analyticAt_fun_sum _ fun l _ => analyticAt_const.mul (analyticAt_pi_iff.mp hF l)
    exact ((hA _).mul (analyticAt_pi_iff.mp hG _)).sub ((hA _).mul (analyticAt_pi_iff.mp hG _))
  have hz : ∀ᶠ t in 𝓝 0, ∃ i, minor i (a i) (b i) t = 0 := by
    filter_upwards [hh] with t ht
    obtain ⟨i, c, hc⟩ := ht
    exact ⟨i, by simp only [minor, hc, Pi.smul_apply, smul_eq_mul, mul_right_comm, sub_self]⟩
  obtain ⟨i, hi⟩ := ComplexGerms.exists_eventually_eq_zero_of_countable _ ha hz
  exact he i hi

private theorem joint_at {B : ModelObj} {r : ℕ} (U : Variation B.M r) {x y : B.X}
    (hw : U.weight = 0) (hy : y ∈ U.patch x) (h : Polarized 0 U.label (U.Q x) (U.H x y)) :
    Joint.rank h = U.pointOrbitRank y := by
  rw [U.chart_orbitRank hy]
  simp only [Joint.rank, Joint.L, Variation.chartLieSpace, hw]

variable {B : ModelObj} {V W : Variation B.M 3} {x : B.X}
    (hv : V.weight = 0) (hw : W.weight = 0)
    (hV : 0 < V.data.p (whole B.X)) (hW : 0 < W.data.p (whole B.X))

include hV hW in
private theorem match_of_rank {z w : ℂ → B.X}
    (hu : AnalyticAt ℂ u 0) (hu' : SpanningGerm u) (hu₀ : u 0 ≠ 0)
    (hg : AnalyticAt ℂ v 0) (hg' : SpanningGerm v) (hg₀ : v 0 ≠ 0)
    (h : ∀ᶠ t in 𝓝 0, z t ∈ V.patch x ∧ w t ∈ W.patch x ∧
      u t ∈ piece V.label (V.H x (z t)) 1 ∧ v t ∈ piece W.label (W.H x (w t)) 1)
    (hr : ∀ᶠ t in 𝓝 0, (W.productSum V (hv.trans hw.symm)).pointOrbitRank ⟨w t, z t⟩ ≤ 1) :
    ∃ e : RationalChange 3, Cross.Similarity (V.Q x) (W.Q x) e ∧ Carries e.l u v ∧
      e.l.mulVec '' piece V.label (V.H x (z 0)) 1 = piece W.label (W.H x (w 0)) 1 := by
  let U := W.productSum V (hv.trans hw.symm)
  have h₁ (a) (ha : a ∈ V.patch x) : Polarized 0 V.label (V.Q x) (V.H x a) := hv ▸ V.polarized _ _ ha
  have h₂ (a) (ha : a ∈ W.patch x) : Polarized 0 W.label (W.Q x) (W.H x a) := hw ▸ W.polarized _ _ ha
  have hs := shape_of_adjacent (h₁ x (V.covers x)) (V.adjacent_of_positive_period hV)
  have ht := shape_of_adjacent (h₂ x (W.covers x)) (W.adjacent_of_positive_period hW)
  have he : ∃ e : RationalChange 3, Cross.Similarity (V.Q x) (W.Q x) e ∧ Carries e.l u v := by
    refine match_germ hu hu' hu₀ hg hg' hg₀ ?_
    filter_upwards [h, hr, hu.continuousAt.eventually_ne hu₀, hg.continuousAt.eventually_ne hg₀]
      with t hh hle hn hm
    let A := h₁ _ hh.1
    let D := h₂ _ hh.2.1
    by_cases ha : Joint.rank A = 0
    · exact .inl (rotation_at_drop A hs ha hn hh.2.2.1)
    by_cases hb : Joint.rank D = 0
    · exact .inr (.inl (rotation_at_drop D ht hb hm hh.2.2.2))
    have hA : Joint.rank A = 1 := by
      have hh := (⟨_, _, _, A, hs⟩ : Dimension.Frame).bounds
      change 0 ≤ Joint.rank A ∧ Joint.rank A ≤ 1 at hh
      omega
    have hD : Joint.rank D = 1 := by
      have hh := (⟨_, _, _, D, ht⟩ : Dimension.Frame).bounds
      change 0 ≤ Joint.rank D ∧ Joint.rank D ≤ 1 at hh
      omega
    have hd : Joint.rank (A.block D) = 1 := by
      have he : Joint.rank (A.block D) = U.pointOrbitRank ⟨w t, z t⟩ :=
        joint_at (B := B.product B) U (x := ⟨x, x⟩) (y := ⟨w t, z t⟩) hv ⟨hh.1, hh.2.1⟩ (A.block D)
      exact le_antisymm (he.trans_le hle) (hA.symm.trans_le (Joint.bounds A D).1)
    obtain ⟨R, hR, hc⟩ := (Joint.rank_one_iff_ray A D hs ht hA hD hh.2.2.1 hn hh.2.2.2 hm).mp hd
    exact .inr (.inr ⟨⟨R, hR⟩, hc⟩)
  obtain ⟨R, hR, he⟩ := he
  obtain ⟨hx, hy, ha, hb⟩ := h.self_of_nhds
  obtain ⟨c, hc⟩ := proportional hg₀ he.self_of_nhds
  obtain ⟨I⟩ := Rotation.exists_indices (h₁ _ hx) hs
  obtain ⟨J⟩ := Rotation.exists_indices (h₂ _ hy) ht
  have hd : R.l.mulVec '' piece V.label (V.H x (z 0)) 1 = piece V.label (R.l * V.H x (z 0)) 1 :=
    (columnSpace_mul ..).symm
  have he₁ : R.l.mulVec (u 0) ∈ piece V.label (R.l * V.H x (z 0)) 1 := hd ▸ mem_image_of_mem _ ha
  have he₂ : R.l.mulVec (u 0) ∈ piece W.label (W.H x (w 0)) 1 := hc.symm ▸ FiniteMonodromy.columns_smul hb c
  have hn := R.reverse.mulVec_v_ne_zero hu₀
  refine ⟨R, hR, he, hd.trans (Subset.antisymm ?_ ?_)⟩
  · exact Cross.top_subset I (R.polarized_pushPairing (h₁ _ hx)).basis hn he₁ he₂
  exact Cross.top_subset J (h₂ _ hy).basis hn he₂ he₁

/-- Conjugate the base point and the parameter jets. The two target
highest-vector germs, in the original flat marking, determine a
single rational similarity whenever the source admits one. -/
theorem transport_match {d N M : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)
    (ha : PrimeChart.ArithmeticProjection.Algebraic p) (V W : Variation (obj p hp).M 3)
    (hv : V.weight = 0) (hw : W.weight = 0)
    (hV : 0 < V.data.p (whole (obj p hp).X)) (hW : 0 < W.data.p (whole (obj p hp).X))
    {x y : (obj p hp).X} {σ : ArithmeticAut} {f g f' g' : ℂ → ℂ} {R : RationalChange 3}
    (hy : σ ∘ (back p x).val = (back p y).val)
    (hf : ∀ n, Related σ.toRingEquiv n f f') (hg : ∀ n, Related σ.toRingEquiv n g g')
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hR : Cross.Similarity (V.Q x) (W.Q x) R)
    (hm : ∀ᶠ t in 𝓝 0, shift x (arc d N (f t)) ∈ V.patch x ∧ shift x (arc d M (g t)) ∈ W.patch x ∧
      ∃ w : Vec 3, w ≠ 0 ∧ w ∈ piece V.label (V.H x (shift x (arc d N (f t)))) 1 ∧
        R.l.mulVec w ∈ piece W.label (W.H x (shift x (arc d M (g t)))) 1)
    (hu : AnalyticAt ℂ u 0) (hu' : SpanningGerm u) (hu₀ : u 0 ≠ 0)
    (hv' : AnalyticAt ℂ v 0) (hv'' : SpanningGerm v) (hv₀ : v 0 ≠ 0)
    (hk : ∀ᶠ t in 𝓝 0, shift y (arc d N (f' t)) ∈ V.patch x ∧ shift y (arc d M (g' t)) ∈ W.patch x ∧
      u t ∈ piece V.label (V.H x (shift y (arc d N (f' t)))) 1 ∧
      v t ∈ piece W.label (W.H x (shift y (arc d M (g' t)))) 1) :
    ∃ e : RationalChange 3, Cross.Similarity (V.Q x) (W.Q x) e ∧ Carries e.l u v ∧
      e.l.mulVec '' piece V.label (V.H x y) 1 = piece W.label (W.H x y) 1 := by
  let A := obj p hp
  let U := W.productSum V (hv.trans hw.symm)
  have ha' := stable p ha hp
  have h₁ := V.domain_one_three hV
  have h₂ := W.domain_one_three hW
  have pa : V.data.a (whole _) ≤ V.data.p (whole _) := by omega
  have pb : W.data.a (whole _) ≤ W.data.p (whole _) := by omega
  have hs : U.ArithmeticSpecials (B := A.product A) :=
    W.productSpecials_of_one (A := A) (B := A) V (hv.trans hw.symm) ha' ha'
      (W.arithmetic_specials_of_domain_le_one (B := A) ha' h₂.le)
      (V.arithmetic_specials_of_domain_le_one (B := A) ha' h₁.le) pb pa h₂.le h₁.le
  have hr : ∀ᶠ t in 𝓝 0, U.pointOrbitRank ⟨shift x (arc d M (g t)), shift x (arc d N (f t))⟩ ≤ 1 := by
    filter_upwards [hm] with t ht
    let a := shift x (arc d N (f t))
    let b := shift x (arc d M (g t))
    obtain ⟨hx, hy, z, hz, he, he'⟩ := ht
    have D : Polarized 0 V.label (V.Q x) (V.H x a) := hv ▸ V.polarized _ _ hx
    have E : Polarized 0 W.label (W.Q x) (W.H x b) := hw ▸ W.polarized _ _ hy
    have hd := shape_of_adjacent D (V.adjacent_of_positive_period hV)
    have hE := shape_of_adjacent E (W.adjacent_of_positive_period hW)
    have hh : Joint.rank (D.block E) = U.pointOrbitRank ⟨b, a⟩ :=
      joint_at (B := A.product A) U (x := ⟨x, x⟩) (y := ⟨b, a⟩) hv ⟨hx, hy⟩ (D.block E)
    rw [← hh, Joint.rank_of_ray D E hd hE hR hz he he']
    exact (⟨_, _, _, D, hd⟩ : Dimension.Frame).bounds.2
  have ht := rank_transfer_arcs hp U hs hy hg hf hg₀ hf₀ hr
  have he := match_of_rank (B := A) hv hw hV hW hu hu' hu₀ hv' hv'' hv₀ hk ht
  simpa only [related_center_zero (hf 1) hf₀, related_center_zero (hg 1) hg₀, arc_zero, shift_zero] using he
end
end ZilberPink.Coordinates.FlagJets.Recenter
