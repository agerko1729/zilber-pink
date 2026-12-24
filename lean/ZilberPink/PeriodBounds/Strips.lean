import ZilberPink.BoundaryCount.Witness
import ZilberPink.CuspEquationsData
import ZilberPink.PeriodReachPoints
import ZilberPink.UniformClassPositive

/-!
# Linear growth of integral middle classes at a normal crossing

The lattice estimate is applied before rescaling. Uniform inversion,
which works on arbitrary complex vectors, is then applied to `v/K`.
This keeps the strip and the linear constant independent of `K`.
-/

namespace ZilberPink.Coordinates.UniformClass

open Matrix Module WeightDescent DiskMetric WeightEstimate
open scoped Matrix.Norms.Elementwise
open private rescale from ZilberPink.UniformClassBound

variable {r : ℕ} {w p : ℤ} {b : Basis (Fin r) ℂ (Vec r)} {A C : ℝ}

theorem linear_bound (hw : w = 2*p) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (hb : ∀ i, Integral (b i)) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ L : ℝ, ∀ (B : Mat r) (f : Fin r → ℝ), Polarized w a Q B → (∀ i, 0 < f i) → (∏ i, f i) = 1 →
      (∀ i, ‖(torusOperator w a B Complex.I).mulVec (b i)‖ ≤ A*f i) →
      (∀ i, sq w a Q B (b i) ≤ C*f i) →
      ∀ K : ℝ, 0 < K → ∀ u, Integral u → u ∈ step a B p → (pairing Q u u).re ≤ K → ‖u‖ ≤ L*K := by
  obtain ⟨M,hM,hm⟩ := linear_of_square Q
  let P := (Q.map (algebraMap ℚ ℂ)).transpose.mulVecLin.toContinuousLinearMap
  obtain ⟨L,hL⟩ := inversion (r := r) ((rows b).det * (weilForm w a Q 1).det) (‖P‖*A) (M*C)
  refine ⟨L,fun B f hB hf hd ha hc K hK u hu hu' hk => ?_⟩
  have ht : ‖(gram b f w a Q B).mulVec u‖ ≤ M*K*C := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [on_class b f hB hw hu.real hu']
    apply rescale (hf i)
    have hs : sq w a Q B u ≤ K := by rwa [sq_middle hB hw hu.real hu']
    have hq := (pairing_bound hB u (hb i).real).trans (mul_le_mul hs (hc i) (DiskMetric.sq_nonneg hB _) hK.le)
    rw [mul_assoc,mul_assoc]
    exact (hm _ _ hu (hb i)).trans (mul_le_mul_of_nonneg_left hq hM.le)
  have hh := hL _ (det_gram b f hB hd) (nonzero b hB) (gram_bound hB (fun i => (hb i).real) hf hA ha)
    ((K:ℂ)⁻¹ • u)
  simp only [mulVec_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
    inv_mul_eq_div, div_le_iff₀ hK] at hh
  exact hh (by rwa [mul_right_comm] at ht)

end ZilberPink.Coordinates.UniformClass

namespace ZilberPink.Coordinates.JointCusp

open Matrix Module WeightDescent DiskMetric NormedSpace Filter Tower
open scoped Topology Matrix.Norms.Elementwise
open private admissible_full from ZilberPink.UniformClassStrip

variable {r k d : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

/-- One strip and one constant work for all positive pairing cutoffs. -/
theorem Pencils.linear_corner (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (hw : w = 2*p) (hk : 0 < k) (R : ℝ) :
    ∃ B ε L : ℝ, 1 < B ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < L ∧ ∀ (z : Vec k) (u : Vec d),
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) → ‖u‖ < ε →
      ‖grade w a (H (z,u)) - generator N z‖ ≤ L ∧
      ∀ K : ℝ, 0 < K → ∀ v, Integral v → v ∈ step a (H (z,u)) p →
        (pairing Q v v).re ≤ K → ‖v‖ ≤ L*K := by
  obtain ⟨F,hF⟩ := h.exists_unwinds hn hk
  obtain ⟨D,b,m,hb,hi,hc⟩ := h.strip_norm hn hk
  obtain ⟨B,C,hB,hC,hc⟩ := hc |R|
  let J := {T : Tower.Order k // ∀ I ∈ T.val.val ++ [Finset.univ], I.Nonempty}
  obtain ⟨A,E,hA,hE,he⟩ := h.uniform_operators hn hF (fun i : J => i.val.property)
    (fun i => hb i.val) (fun i j => (hi i.val j).real) (fun i => i.property) (abs_nonneg R)
  choose M hM using fun T : Tower.Order k => UniformClass.linear_bound hw a Q (hi T) hE.le hC.le
  obtain ⟨L,hL⟩ := (Set.finite_range M).bddAbove
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨b₀,h₀⟩ := down_small (k := k) hε
  refine ⟨max B (max A b₀),min ε (1/2),max E L,hB.trans_le (le_max_left ..),by positivity,
    (min_le_right ..).trans (by norm_num),hE.trans_le (le_max_left ..),fun z u hz hr hu => ?_⟩
  have hz' (i) := (le_max_right B (max A b₀)).trans (hz i)
  have hu' := hu.le.trans (min_le_right ..)
  have he' := he (show (down z,u) ∈ Metric.ball 0 ε from mem_ball_zero_iff.mpr
    (max_lt (h₀ z (fun i => (le_max_right ..).trans (hz' i))) (hu.trans_le (min_le_left ..))))
  let y := minimum (fun i => (z i).im)
  obtain ⟨T,hy,ht,hq⟩ := hc z (fun i => (le_max_left ..).trans (hz i)) (fun i => (hr i).trans (le_abs_self R))
  have hy' : admissible y A T.val.val := by
    refine admissible_mono (admissible_full hy) (show A ≤ y Finset.univ from ?_)
    rw [show y _ = minimum _ _ from rfl,minimum,dif_pos ⟨⟨0,hk⟩,Finset.mem_univ _⟩]
    exact Finset.le_inf' _ _ fun i _ => (le_max_left ..).trans (hz' i)
  let j : J := ⟨T,StepFrame.nonempty_faces (zero_lt_one.trans hB) hy⟩
  obtain ⟨hg,hd⟩ := he' j z y rfl hy' ht
  have hp := (h.marked _ (ht.inside hy (zero_lt_one.trans hB) hu')).1
  refine ⟨hg.trans (le_max_left ..),fun K hK v hv hs hv' => le_trans ?_
    (mul_le_mul_of_nonneg_right ((hL (Set.mem_range_self T)).trans (le_max_right ..)) hK.le)⟩
  refine hM T _ (fun i => factor y (m T i) T.val.val) hp (fun i => factor_pos _ hy (zero_lt_one.trans hB))
    (Corner.total_product (hb T) (admissible_mono hy hB.le)) hd ?_ K hK v hv hs hv'
  intro i
  have hh := (hq u hu' (b T i)).2
  rwa [Tower.normSq_basis] at hh

open EndHodge

theorem Logs.endomorphisms (hn : Logs N) : Logs (EndHodge.ad ∘ N) := by
  refine ⟨fun i => nilpotent_ad (hn.nilp i),fun i => rational_ad (hn.rational i),fun i j => ?_⟩
  change EndHodge.ad (N i) * EndHodge.ad (N j) = EndHodge.ad (N j) * EndHodge.ad (N i)
  simp only [EndHodge.ad,sub_mul,mul_sub,pair_mul,one_mul,mul_one,(hn.commute i j).eq]
  abel

theorem Pencils.endomorphisms (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) :
    Pencils 0 (EndHodge.label a) (form Q) (EndHodge.action ∘ H) (fun i => exp (EndHodge.ad (N i))) := by
  have he (i) : exp (EndHodge.ad (N i)) = EndHodge.action (exp (N i)) := by
    simpa [HodgeMinors.phase] using phase_ad (hn.nilp i) 1
  have hQ := (h.marked _ (base k d).property).1.nondegenerate
  simp only [he]
  refine ⟨?_,?_,?_,fun i => pairing_transport hQ hQ (h.isometry i)⟩
  · intro x hx
    have hm := h.marked x hx
    refine ⟨EndHodge.polarized hm.1,?_⟩
    intro e u hu h₀
    obtain ⟨S,hS⟩ := hm.2 u hu h₀
    have hs := hu.continuousAt.eventually (isOpen_region.mem_nhds (h₀.symm ▸ hx))
    exact ⟨_,EndHodge.horizontalFrame hS (hs.mono fun _ hy => (h.marked _ hy).1.basis)⟩
  · intro x hx i
    simp only [Function.comp_apply,h.shift _ hx,EndHodge.action_mul]
  intro i
  have hd : (exp (N i)).det ≠ 0 := by simpa [HodgeMinors.phase] using HodgeMinors.phase_det (N i) 1
  simp only [← action_map_hom _ hd,h.real]

/-- A strip of width one on the powered chart covers a punctured neighborhood
in the original chart. -/
theorem power_strip (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0 : Vec k × Vec d), divisor x ≠ 0 → ∃ z : Vec k, power m (down z) = x.1 ∧
      (∀ i, B ≤ (z i).im) ∧ (∀ i, |(z i).re| ≤ 1) ∧ ‖x.2‖ < ε := by
  have hh := eventually_all.mpr fun i => lifts_large (k := k) (d := d) (B*(m i:ℝ))
  filter_upwards [hh,Metric.ball_mem_nhds (0 : Vec k × Vec d) hε] with x hx hu hd
  let z : Vec k := fun i => lifts x.1 i / (↑(m i : ℝ) : ℂ)
  have hp (i) : (0:ℝ) < m i := Nat.cast_pos.mpr (hm i)
  refine ⟨z,?_,?_,?_,(max_lt_iff.mp (mem_ball_zero_iff.mp hu)).2⟩
  · have he : scale m z = lifts x.1 := by
      ext i
      exact mul_div_cancel₀ _ (by exact_mod_cast (hm i).ne' : (m i:ℂ) ≠ 0)
    rw [← down_scale,he,down_lifts (divisor_ne.mp hd)]
  · intro i
    unfold z
    rw [Complex.div_ofReal_im,le_div_iff₀ (hp i)]
    exact hx i hd i
  intro i
  unfold z
  rw [Complex.div_ofReal_re,abs_div,abs_of_pos (hp i),div_le_one (hp i)]
  exact (HodgeMinors.logCoord_re _).trans (by exact_mod_cast hm i)

end ZilberPink.Coordinates.JointCusp

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Matrix JointCusp EndHodge RationalAdvance GradingProjector
open scoped Matrix.Norms.Elementwise

variable {A : ModelObj} {r k d : ℕ} {V : Variation A.M r} {f : Vec k × Vec d → A.X}

/-- In one boundary marking the full point Lie projector has integral
numerator entries of size at most a constant times its least denominator squared. -/
theorem short_projector (D : V.PowerCusp f) (hk : 0 < k) (R : ℝ) :
    ∃ B ε C : ℝ, 1 < B ∧ 0 < ε ∧ 0 < C ∧ ∀ (z : Vec k) (u : Vec d),
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) → ‖u‖ < ε →
      let x := f (power D.m (down z),u)
      let H := lieDenominator V (ZilberPink.point x)
      ∃ γ : Path (A.M.point x) (A.M.point D.center), (V.transportedFrame γ).val = D.H (z,u) ∧
      ∃ (P : Projector (form (V.Q D.center)) (subspace (lieSpace
          (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame γ).basis)))) (b : ℤ),
        b ≠ 0 ∧ b.natAbs = H ∧ FixedSpan.Integral ((b:ℂ) • P.val) ∧
        ∀ i j, ‖((b:ℂ) • P.val) i j‖ ≤ C * (H:ℝ)^2 := by
  have hh := (D.pencils.endomorphisms D.logs).endomorphisms D.logs.endomorphisms
  obtain ⟨B,ε,L,hB,hε,hε',hL,h⟩ := hh.linear_corner D.logs.endomorphisms.endomorphisms (p:=0) rfl hk R
  refine ⟨B,ε,L*(1+(r:ℝ))^2,hB,hε,by positivity,?_⟩
  intro z u hz hr hu x H
  have ht : (z,u) ∈ region k d :=
    ⟨fun i => (zero_lt_one.trans hB).trans_le (hz i),mem_ball_zero_iff.mpr (hu.trans_le hε')⟩
  obtain ⟨γ,he⟩ := D.transport _ ht
  obtain ⟨y,hy,_,P,b,hb,hi,hb'⟩ := lieDenominator_spec V (ZilberPink.point x)
  have : y = x := Set.mem_singleton_iff.mp hy
  subst y
  obtain ⟨P',hP⟩ := transport_projector V γ P
  have hi' := (hP b).mp hi
  refine ⟨γ,he,P',b,hb,hb',hi',?_⟩
  have hF := V.polarized_transportedFrame γ
  let G := rational_pointGroup V.weight V.label _ hF.basis
  obtain ⟨hv,hs,hq⟩ := projector_middle hF P' (GradingLie.rational_lie G) (GradingLie.closed_lie G)
    (grade_mem_lie _ _ _ hF.basis) b hb hi'
  let v := pack ((b:ℂ) • P'.val)
  change v ∈ step _ (EndHodge.action (EndHodge.action (V.transportedFrame γ).val)) _ at hs
  rw [he] at hs
  change b.natAbs = H at hb'
  have hH : 0 < H := hb' ▸ Int.natAbs_pos.mpr hb
  have hnorm : ‖v‖ ≤ L*(1+(r:ℝ))^2*(H:ℝ)^2 := by
    rw [mul_assoc L]
    refine (h z u hz hr hu).2 _ (by positivity) v hv hs (hq.trans ?_)
    rw [hb',Nat.cast_mul,mul_pow,mul_comm]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  intro i j
  simpa only [v,pack_index] using (norm_le_pi_norm v (Segre.index i j)).trans hnorm

end ZilberPink.Coordinates.Variation.PowerCusp

/-!
## A finite cover by marked strips

Each parametrization has homogeneous base coordinates and an untwisted
period filtration analytic at zero. Its cutoff may be chosen separately
before taking a finite subcover. The parametrizations need not be injective.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter JointCusp ArcResolution ComplexGerms
open scoped Topology

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

structure StripChart where
  k : ℕ
  positive : 0 < k
  g : Vec k → Vec A.n
  analytic : AnalyticOnNhd ℂ g (Metric.ball 0 1)
  nonzero : g 0 ≠ 0
  source : ∀ t ∈ Metric.ball 0 1, t ∈ torus k → g t ∈ A.M.repCone ∧ g t ≠ 0
  cusp : V.PowerCusp (fun t : Vec k × Vec 0 => A.M.vectorPoint (g t.1))

namespace StripChart

variable {V}

def domain (S : V.StripChart) (B : ℝ) : Set (Vec S.k) :=
  {z | (∀ i, B ≤ (z i).im) ∧ (∀ i, |(z i).re| ≤ 1)}

noncomputable def base (S : V.StripChart) (z : Vec S.k) : A.X :=
  A.M.vectorPoint (S.g (power S.cusp.m (down z)))

/-- Retain the homogeneous coordinates in the ultrafilter lifting argument.
A constant parametrization can use one dummy coordinate. -/
private theorem positive_lift (F : Ultrafilter A.X) :
    ∃ (k : ℕ) (_ : 0 < k) (g : Vec k → Vec A.n),
      AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧ g 0 ≠ 0 ∧
      (∀ t ∈ Metric.ball 0 1, t ∈ torus k → g t ∈ A.M.repCone ∧ g t ≠ 0) ∧
      (F : Filter _) ≤ Filter.map (A.M.vectorPoint ∘ g) (𝓝[torus k] 0) := by
  obtain ⟨v,hv,hf⟩ := A.M.unitVector_limit F
  have h : A.M.repCone ∈ F.map A.M.unitVector := by
    change ∀ᶠ x in (F : Filter _), A.M.unitVector x ∈ A.M.repCone
    exact Eventually.of_forall fun x => A.M.coneOf_subset_repCone _ (A.M.unitVector_mem x)
  obtain ⟨k,g,hg,h₀,hm,hq⟩ := A.M.exists_punctured_vector resolves hv (F := F.map A.M.unitVector) hf h
  have he : A.M.vectorPoint ∘ A.M.unitVector = id := funext fun t => A.M.vectorPoint_unitVector t
  have hh : Filter.map A.M.vectorPoint (↑(F.map A.M.unitVector) : Filter _) ≤
      Filter.map A.M.vectorPoint (Filter.map g (𝓝[torus k] 0)) := map_mono hm
  rw [Ultrafilter.coe_map,Filter.map_map,Filter.map_map,he,Filter.map_id] at hh
  rcases k.eq_zero_or_pos with rfl | hk
  · have hq' := hq 0 (Metric.mem_ball_self zero_lt_one) (fun i => Fin.elim0 i)
    refine ⟨1,zero_lt_one,fun _ => g 0,fun _ _ => analyticAt_const,hq'.2,fun _ _ _ => hq',?_⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus (0 : Vec 1))
    intro T hT
    obtain ⟨_,ht⟩ := Filter.nonempty_of_mem (show {t : Vec 1 | A.M.vectorPoint (g 0) ∈ T} ∈ 𝓝[torus 1] 0 from hT)
    exact hh (show ∀ᶠ t in 𝓝[torus 0] 0, A.M.vectorPoint (g t) ∈ T from
      Eventually.of_forall fun t => (Subsingleton.elim t 0) ▸ ht)
  exact ⟨k,hk,g,hg,h₀.symm ▸ hv,hq,hh⟩

/-- The depth of every chart can be prescribed before extracting the cover. -/
theorem exists_cover (B : V.StripChart → ℝ) :
    ∃ J : Finset V.StripChart, ∀ x, ∃ S ∈ J, x ∈ S.base '' S.domain (B S) := by
  obtain ⟨J,hJ⟩ := finite_cover_of_ultra (⊤ : Filter A.X)
    (fun S : V.StripChart => S.base '' S.domain (B S)) (by
    intro F _
    obtain ⟨k,hk,g,hg,h₀,hq,hm⟩ := positive_lift F
    obtain ⟨D⟩ := V.exists_powerCusp (f := fun x : Vec k × Vec 0 => A.M.vectorPoint (g x.1)) hk (by
      intro x hx _
      have ht : x.1 ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr
        ((pi_norm_lt_iff zero_lt_one).mpr fun i => (hx i).2)
      have hb : x.1 ∈ torus k := fun i => (hx i).1
      intro d q ha he
      exact A.M.vectorPoint_source (hg _ ht) (((Metric.isOpen_ball.eventually_mem ht).and
        (open_torus.eventually_mem hb)).mono fun u hu => (hq u hu.1 hu.2).1) (hq _ ht hb).2
        (Prod.fst ∘ q) (analyticAt_fst.comp ha) (congrArg Prod.fst he))
    let S : V.StripChart := ⟨k,hk,g,hg,h₀,hq,D⟩
    have h := power_strip (d := 0) D.m D.positive (B S) zero_lt_one
    have ht : Tendsto (fun t : Vec k => (t,(0:Vec 0))) (𝓝[torus k] 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨S,hm ?_⟩
    change ∀ᶠ t in 𝓝[torus k] 0, A.M.vectorPoint (g t) ∈ S.base '' S.domain (B S)
    filter_upwards [ht.eventually h,self_mem_nhdsWithin] with t h ht
    obtain ⟨z,hz,hi,hr,_⟩ := h (divisor_ne.mpr ht)
    exact ⟨z,⟨hi,hr⟩,congrArg (A.M.vectorPoint ∘ g) hz⟩)
  exact ⟨J,eventually_top.mp hJ⟩

open EndHodge RationalAdvance GradingProjector

/-- One quadratic numerator bound holds throughout finitely many strips
whose base images cover the entire model. -/
theorem projector_cover (cut : V.StripChart → ℝ) :
    ∃ (J : Finset V.StripChart) (B : V.StripChart → ℝ) (C : ℝ), 0 < C ∧
      (∀ x, ∃ S ∈ J, x ∈ S.base '' S.domain (B S)) ∧
      ∀ S ∈ J, cut S ≤ B S ∧ 1 < B S ∧ ∀ z ∈ S.domain (B S),
        let H := lieDenominator V (ZilberPink.point (S.base z))
        ∃ γ : Path (A.M.point (S.base z)) (A.M.point S.cusp.center),
          (V.transportedFrame γ).val = S.cusp.H (z,0) ∧
          ∃ (P : Projector (form (V.Q S.cusp.center)) (subspace (lieSpace
              (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame γ).basis)))) (b : ℤ),
            b ≠ 0 ∧ b.natAbs = H ∧ FixedSpan.Integral ((b:ℂ) • P.val) ∧
            ∀ i j, ‖((b:ℂ) • P.val) i j‖ ≤ C * (H:ℝ)^2 := by
  choose B ε L hB hε hL h using fun S : V.StripChart => S.cusp.short_projector S.positive 1
  let K := fun S => max (cut S) (B S)
  obtain ⟨J,hJ⟩ := exists_cover K
  obtain ⟨C,hC⟩ := (J.finite_toSet.image L).bddAbove
  refine ⟨J,K,max 1 C,by positivity,hJ,fun S hS =>
    ⟨le_max_left ..,(hB S).trans_le (le_max_right ..),?_⟩⟩
  intro z hz H
  obtain ⟨γ,he,P,b,hb,hd,hi,hp⟩ := h S z 0 (fun i => (le_max_right ..).trans (hz.1 i)) hz.2 (by simpa using hε S)
  exact ⟨γ,he,P,b,hb,hd,hi,fun i j => (hp i j).trans (mul_le_mul_of_nonneg_right
    ((hC ⟨S,hS,rfl⟩).trans (le_max_right ..)) (sq_nonneg _))⟩

end StripChart
end ZilberPink.Coordinates.Variation
