import ZilberPink.DirichletIterationTrial
import ZilberPink.DirichletIterationSelect
import ZilberPink.DirichletWeightedAdjoint
import ZilberPink.TrialSmoothFamily

/-!
# From the infimum to smooth competitors with common end values
-/

/-!
## Integrated excess of a sequence of bounded competitors
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {W V : Set ℂ} {B C ε : ℝ} {f : ℕ → ℂ → ℝ}

def excess (f : ℂ → ℝ) (B : ℝ) (x : ℂ) := max (f x - B) 0

theorem continuousOn_excess {g : ℂ → ℝ} (h : ContinuousOn g W) (b : ℝ) : ContinuousOn (excess g b) W :=
  (show Continuous (fun x : ℝ => max (x-b) 0) from (continuous_id.sub continuous_const).max continuous_const).comp_continuousOn h

theorem excess_le {g : ℂ → ℝ} (x : ℂ) : g x ≤ B + excess g B x :=
  (sub_le_iff_le_add').mp (le_max_left _ _)

theorem excess_smaller (hW : IsCompact W) (hf : ∀ n, ContinuousOn (f n) W)
    (hC : ∀ n x, x ∈ W → f n x ≤ C) (h : ∀ x ∈ W, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in W, excess (f n) B x) ≤ ε := by
  have hs (n : ℕ) : ContinuousOn (excess (f n) B) W := continuousOn_excess (hf n) B
  have ht : Tendsto (fun n => ∫ x in W, excess (f n) B x) atTop (𝓝 (∫ _ in W, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max (C-B) 0)
      (fun n => (hs n).aestronglyMeasurable hW.isClosed.measurableSet) (integrableOn_const hW.measure_ne_top) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hW.isClosed.measurableSet] with x hx
      rw [excess,Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_right (hC n x hx) B) le_rfl
    filter_upwards [ae_restrict_mem hW.isClosed.measurableSet] with x hx
    exact tendsto_const_nhds.congr' ((h x hx).mono fun _ hy => (max_eq_right (sub_nonpos.mpr hy)).symm)
  rw [integral_zero] at ht
  exact (ht.eventually (eventually_lt_nhds hε)).mono fun _ hh => hh.le

theorem eventual_integral (hW : IsCompact W) (hf : ∀ n, ContinuousOn (f n) W)
    (hC : ∀ n x, x ∈ W → f n x ≤ C) (h : ∀ x ∈ W, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x in W, f n x) ≤ volume.real W*B + ε := by
  filter_upwards [excess_smaller hW hf hC h hε] with n hn
  have hi : IntegrableOn (excess (f n) B) W :=
    (continuousOn_excess (hf n) B).integrableOn_compact hW
  have hb : IntegrableOn (fun _ : ℂ => B) W := integrableOn_const hW.measure_ne_top
  calc
    _ ≤ ∫ x in W, B + excess (f n) B x := setIntegral_mono_on ((hf n).integrableOn_compact hW)
      (hb.add hi) hW.isClosed.measurableSet (fun _ _ => excess_le _)
    _ ≤ _ := by rw [integral_add hb hi,setIntegral_const,smul_eq_mul]; exact add_le_add le_rfl hn

theorem eventual_translates (hW : IsCompact W) (hV : IsCompact V) (hf : ∀ n, Continuous (f n))
    (hC : ∀ n x, f n x ≤ C) (hout : ∀ n x, x ∉ V → f n x ≤ B)
    (h : ∀ x ∈ V, ∀ᶠ n in atTop, f n x ≤ B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℂ, (∫ x in W, f n (x+a)) ≤ volume.real W*B + ε := by
  filter_upwards [excess_smaller hV (fun n => (hf n).continuousOn) (fun n x _ => hC n x) h hε] with n hn a
  let g := excess (f n) B
  have hg : Continuous g := ((hf n).sub continuous_const).max continuous_const
  have h0 (x : ℂ) (hx : x ∉ V) : g x = 0 := max_eq_right (sub_nonpos.mpr (hout n x hx))
  have hi : Integrable g := hg.integrable_of_hasCompactSupport
    (hV.of_isClosed_subset (isClosed_tsupport g)
      (closure_minimal (fun x hx => by_contra fun hy => hx (h0 x hy)) hV.isClosed))
  have ha := hi.comp_add_right a
  have ht : (∫ x in W, g (x+a)) ≤ ε := by
    calc
      _ ≤ ∫ x, g (x+a) := setIntegral_le_integral ha (.of_forall fun _ => le_max_right _ _)
      _ = ∫ x in V, g x := by rw [integral_add_right_eq_self,setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      _ ≤ _ := hn
  have hb : IntegrableOn (fun _ : ℂ => B) W := integrableOn_const hW.measure_ne_top
  have hfi : IntegrableOn (fun x => f n (x+a)) W :=
    ((hf n).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact hW
  calc
    _ ≤ ∫ x in W, B + g (x+a) := setIntegral_mono_on hfi (hb.add ha.integrableOn)
      hW.isClosed.measurableSet (fun _ _ => excess_le _)
    _ ≤ _ := by rw [integral_add hb ha.integrableOn,setIntegral_const,smul_eq_mul]; exact add_le_add le_rfl ht

end
end ZilberPink.Energy.Dirichlet.Weighted

/-!
## Starting the iteration from finitely many almost optimal competitors
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Hermitian Cut MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

variable {α F Ω : Type} [Fintype α] [Group F] [TopologicalSpace Ω] [Nonempty Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K W U : Set ℂ} (B : Deformation U)
    {e : ℂ → ℝ} {τ M ε b : ℝ}

theorem seed_of_competitors (ho : IsOpen U) (hw : IsCompact W) (hu : W ⊆ U)
    (he : ContinuousOn e W) (he0 : ∀ t ∈ W, 0 ≤ e t)
    (hc : IsCompact K) (hk : K ⊆ X.base) (hn : volume (frontier K) = 0)
    (P : α → Packet X ρ K) (k : α) (hconst : ∀ t, ((P k).metric t).value = ((P k).metric 0).value)
    (hA : ∀ j, AgreesOutside ((P j).metric 0) ((P k).metric 0) (interior K))
    (hi : IntegrableOn ((P k).metric 0).baseDensity X.base) (hτ : τ ∈ Icc 0 1)
    (hs : ∀ t ∈ W, (B.reference ((P k).metric 0) t).total ((B.covers X t).base \ B.domains K t) ≤ τ)
    (hM : ∀ j t, (P j).price Deformation.still t ≤ M)
    (hbest : ∀ t ∈ W, ∃ j, (P j).price B t + τ - e t < b)
    (hε : volume.real W * b < ε) :
    Nonempty (Seed B X ρ W e ε (volume.real W*M+1)) := by
  classical
  let O := fun j => thickening 1 W ∩ interior {t | t ∈ W → (P j).price B t + τ - e t < b}
  let V := cthickening 1 W
  have hV : IsCompact V := hw.cthickening
  have hO (j : α) : IsOpen (O j) := isOpen_thickening.inter isOpen_interior
  have hsub (j : α) : O j ⊆ V := inter_subset_left.trans (thickening_subset_cthickening _ _)
  have hcov (t : ℂ) (ht : t ∈ W) : ∃ j ∈ Finset.univ, t ∈ O j := by
    obtain ⟨j,hj⟩ := hbest t ht
    have hv : ContinuousOn (fun x => (P j).price B x + τ - e x) W :=
      ((((P j).continuousOn_price B hc hk hn ho).mono hu).add continuousOn_const).sub he
    have hh : ∀ᶠ y in 𝓝[W] t, (P j).price B y + τ - e y < b := (hv t ht).eventually (gt_mem_nhds hj)
    exact ⟨j,Finset.mem_univ _,self_subset_thickening zero_lt_one _ ht,
      mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp hh)⟩
  obtain ⟨Q,hQ,⟨C,hC⟩,hout,hin⟩ := select_packets P O k hc hk hO hA hM Finset.univ
  have htail (n : ℕ) (t : ℂ) (ht : t ∉ V) : ((Q n).metric t).value = ((P k).metric t).value :=
    hout n t fun j _ hx => ht (hsub j hx)
  let f := fun n => (Q n).price Deformation.still
  let g := fun n t => (Q n).price B t + τ - e t
  have hf (n : ℕ) : Continuous (f n) := continuousOn_univ.mp
    ((Q n).continuousOn_price Deformation.still hc hk hn isOpen_univ)
  have hfk (n : ℕ) (j : α) (t : ℂ) (ht : ((Q n).metric t).value = ((P j).metric t).value) : f n t ≤ M :=
    ((Q n).price_congr (P j) Deformation.still hc hk ht).le.trans (hM j t)
  have hlim (t : ℂ) : ∀ᶠ n in atTop, f n t ≤ M := by
    by_cases ha : ∃ j ∈ Finset.univ, t ∈ O j
    · obtain ⟨j,_,_,hj⟩ := hin t ha
      exact hj.mono fun _ hn' => hfk _ j _ hn'
    push Not at ha
    exact .of_forall fun n => hfk n k t (hout n t ha)
  have hfm := eventual_translates hw hV hf hC (fun n t ht => hfk n k t (htail n t ht))
    (fun t _ => hlim t) zero_lt_one
  have hg (n : ℕ) : ContinuousOn (g n) W :=
    ((((Q n).continuousOn_price B hc hk hn ho).mono hu).add continuousOn_const).sub he
  have hgc (n : ℕ) (t : ℂ) (ht : t ∈ W) : g n t ≤ 2*C+1 := by
    unfold g
    linarith only [(Q n).price_le B hc hk t,hC n t,he0 t ht,hτ.2]
  have hgl (t : ℂ) (ht : t ∈ W) : ∀ᶠ n in atTop, g n t ≤ b := by
    obtain ⟨j,_,hj,hj'⟩ := hin t (hcov t ht)
    have ha : (P j).price B t + τ - e t < b := interior_subset hj.2 ht
    filter_upwards [hj'] with n hn'
    unfold g
    rw [(Q n).price_congr (P j) B hc hk hn']
    exact ha.le
  obtain ⟨n,hm,hb⟩ := (hfm.and (eventual_integral hw hg hgc hgl (sub_pos.mpr hε))).exists
  have ht : (Q n).Repeats := (Q n).repeats_of_outside hV _ (fun t hy => (htail n t hy).trans (hconst t))
  exact ⟨⟨K,hc,hk,hn,Q n,ht,(P k).metric 0,(hQ n).mono interior_subset,hi,τ,hτ,hs,
    hb.trans_eq (by ring),hm⟩⟩

end
end ZilberPink.Energy.Dirichlet.Weighted

/-! ## Choosing the initial competitors -/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian MeasureTheory Weighted
open scoped Topology
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] [Nonempty Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) {L : FlatMetric X ρ}
    (hi : IntegrableOn L.baseDensity X.base) {e : ℂ → ℝ} {ε M : ℝ}

private theorem tolerance (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ 4*d ≤ 1 ∧ volume.real W * (6*d) < ε := by
  let d := min (1/4) (ε/(6*(1+volume.real W)))
  have ha : 0 < 6*(1+volume.real W) := by positivity
  have hd : 0 < d := lt_min (by norm_num) (div_pos hε ha)
  have hu : d ≤ 1/4 := min_le_left _ _
  have he : d*(6*(1+volume.real W)) ≤ ε := (le_div_iff₀ ha).mp (min_le_right _ _)
  exact ⟨d,hd,by linarith only [hu],by linarith only [he,hd]⟩

include hp hi in
theorem exists_seed (ho : IsOpen U) (hw : IsCompact W) (hu : W ⊆ U) (hne : W.Nonempty)
    (he : ContinuousOn e W) (heq : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ)
    (hM : ∀ t ∈ W, e t ≤ M) (hε : 0 < ε) :
    Nonempty (Seed B X ρ W e ε (volume.real W*(2*(M+1))+1)) := by
  classical
  obtain ⟨d,hd,hd',he'⟩ := tolerance (W := W) hε
  obtain ⟨I,hI,H,K,hc,hk,hag,hint,hm,hbest⟩ := B.finite_trials hp hi hw hu hne he heq hd
  let i₀ : ↥I := ⟨hI.choose,hI.choose_spec⟩
  have hE : Exhausts (round P 1 1) X.base := hp.symm ▸ round_exhausts P 1 zero_lt_one
  obtain ⟨n,hn,ht⟩ := ((hE.eventually_interior K hc hk).and
    ((hE.tail (hint i₀)).eventually (eventually_lt_nhds hd))).exists
  let D := round P 1 1 n
  have hD : IsCompact D := hE.compact n
  have hx : D ⊆ X.base := hE.inside n
  obtain ⟨G,hg,hs,ho',hcost,htail⟩ := B.exists_smooth_competitors H hint hc hn hD hx
    (fun p h i j => (hag i p h).trans (hag j p h).symm) hd
  let Q : ↥I → Packet X ρ D := fun i => Packet.constant (G i) (fun p hp' => hs p hp' i)
  have hle (i : ↥I) (t : ℂ) : (Q i).price B t ≤ B.movedTotal (H i) t + d := by
    have hh : (B.reference (G i) t).total (B.domains D t) ≤ B.movedTotal (G i) t :=
      setIntegral_mono_set (B.integrable (hg i) t) (.of_forall (B.reference (G i) t).baseDensity_nonneg)
        (.of_forall (image_mono hx))
    exact hh.trans (hcost i t)
  have h₀ (t : ℂ) (ht' : t ∈ W) : 0 ≤ e t := by
    rw [heq t ht']
    exact mul_nonneg (by norm_num) (wholeEnergy_nonneg ⟨_,B.reference L t,B.integrable hi t,rfl⟩)
  have hτ (t : ℂ) : (B.reference (G i₀) t).total ((B.covers X t).base \ B.domains D t) ≤ 4*d := by
    have hh : (G i₀).total (X.base \ D) ≤ (H i₀).total (X.base \ D) + d := htail i₀
    have ha := B.tail_le (G i₀) t hD.isClosed (hg i₀)
    change (H i₀).total (X.base \ D) < d at ht
    linarith only [hh,ha,ht]
  have hQ (i : ↥I) (t : ℂ) : (Q i).price still t ≤ 2*(M+1) := by
    rw [(Q i).price_still hD hx t]
    have ha : (G i).total D ≤ 2*(Q i).price B i.val.val := (B.compact_distortion (G i) i.val.val hD hx).2
    change (G i).total D ≤ _
    linarith only [ha,hle i i.val.val,hm i,hM i.val.val i.val.property,hd']
  have hb (t : ℂ) (ht' : t ∈ W) : ∃ i, (Q i).price B t + 4*d - e t < 6*d := by
    obtain ⟨i,hb⟩ := hbest t ht'
    exact ⟨i,by linarith only [hb,hle i t]⟩
  exact seed_of_competitors B ho hw hu he h₀ hD hx (core_null _ _ _) Q i₀ (fun _ => rfl)
    (fun i p hp' => ho' p hp' i i₀) (hg i₀) ⟨by positivity,hd'⟩ (fun t _ => hτ t) hQ hb he'

end
end ZilberPink.Energy.Dirichlet.Deformation
