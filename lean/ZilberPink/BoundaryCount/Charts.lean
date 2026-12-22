import ZilberPink.ACKGlobal
import ZilberPink.ACLPoints
import ZilberPink.CurveBoundaryCover
import ZilberPink.PointBounds.Curves
import ZilberPink.YPLine

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter Energy.Hermitian Energy.Hermitian.EndCover PuncturedLine
open scoped Topology

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n} {P : Finset ℂ}
    (G : N.CurveProjection P)

/-- Keep the actual power map and its lift parameter from
`exists_branches_over` (ACKProjection). -/
theorem exists_power_branches {g : ℂ → ℂ} {p : ℂ} (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ g t ∉ P) :
    ∃ (I : Type) (_ : Finite I) (F : I → ℂ → T) (s : ℝ) (d : ℕ), 0 < s ∧ 0 < d ∧
      (∀ i t, t ∈ finiteEnd 0 1 → AffineLine.coord (G.f (F i t)) = g (powerDisk p s d t)) ∧
      (∀ i t, t ∈ finiteEnd 0 1 → N.HolomorphicCurveAt (F i) t) ∧
      ∀ U ∈ 𝓝[≠] (0 : ℂ), ∀ᶠ t in 𝓝[≠] p, ∀ y : T, AffineLine.coord (G.f y) = g t →
        ∃ i, ∃ u ∈ U, u ∈ finiteEnd 0 1 ∧ powerDisk p s d u = t ∧ F i u = y := by
  classical
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hg)
  have hh (t) (ht : t ∈ finiteEnd p R) : AnalyticAt ℂ g t ∧ g t ∉ P :=
    hU (by simpa only [Metric.mem_ball,dist_eq_norm] using ht.2) (sub_ne_zero.mp (norm_pos_iff.mp ht.1))
  obtain ⟨q,hq⟩ := (hg.mono fun _ h => h.2).exists
  let a : ℂ → PathCover.punctured P := fun t => if h : g t ∉ P then ⟨g t,h⟩ else ⟨g q,hq⟩
  have he (t) (ht : t ∈ finiteEnd p R) : (a t).val = g t := by simp [a,(hh t ht).2]
  have hc : ContinuousOn a (finiteEnd p R) := by
    intro t ht
    apply tendsto_subtype_rng.mpr
    rw [he _ ht]
    exact ((hh t ht).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun _ hu => (he _ hu).symm)
  let b := AffineLine.classicalLine P ∘ a
  obtain ⟨I,hI,d,L,hd,hL⟩ := exists_disk_lifts G.cover G.finite hR
    ((AffineLine.classicalLine P).continuous.comp_continuousOn hc)
  let A := powerDisk p (R/2) d
  let F := fun i => N.value ∘ L i
  have he' (z) (hn : z ≠ 0) (hz : ‖z‖ < 1) (y : T) :
      AffineLine.coord (G.f y) = g (A z) ↔ N.point y ∈ range (fun i => L i z) := by
    obtain ⟨hm,_,hcov⟩ := hL z hn hz
    rw [← hcov,mem_preimage,mem_singleton_iff,← he _ hm]
    change AffineLine.coord (G.f y) = AffineLine.coord (AffineLine.of _ _) ↔
      (AffineLine.model P).point (G.f y) = b (A z)
    exact ⟨fun h => congrArg _ (AffineLine.coord_injective h),fun h => congrArg (AffineLine.coord ∘ (AffineLine.model P).value) h⟩
  refine ⟨I,hI,F,R/2,d,half_pos hR,hd,fun i z hz => ?_,fun i z hz => ?_,fun U hU => ?_⟩
  · exact (he' z (by simpa using hz.1) (by simpa using hz.2) _).mpr ⟨i,rfl⟩
  · have hn : z ≠ 0 := by simpa using hz.1
    have hu : ‖z‖ < 1 := by simpa using hz.2
    obtain ⟨hm,hc,_⟩ := hL z hn hu
    apply G.holomorphicCurveAt_of_lift (hc i)
    apply (((hh _ hm).1).comp (analytic_powerDisk ..)).congr
    filter_upwards [eventually_ne_nhds hn,continuousAt_id.norm.eventually_lt continuousAt_const hu] with t ht ht'
    exact ((he' t ht ht' (F i t)).mpr ⟨i,rfl⟩).symm
  filter_upwards [eventually_powerDisk_image (p := p) (half_pos hR) hd hU] with t ht y hy
  obtain ⟨z,hz,hn,hu,rfl⟩ := ht
  obtain ⟨i,hi⟩ := (he' z hn hu y).mp hy
  exact ⟨i,z,hz,by simpa [finiteEnd] using And.intro hn hu,rfl,congrArg N.value hi⟩

theorem finite_power_fiber {p : ℂ} {s : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) (w : ℂ) :
    {z | powerDisk p s d z = w}.Finite := by
  let f := Polynomial.C p + Polynomial.C ((s:ℂ)*Complex.I) * Polynomial.X^d - Polynomial.C w
  have he (z : ℂ) : f.eval z = powerDisk p s d z - w := by simp [f,powerDisk]
  have h : f ≠ 0 := by
    intro hf
    have h₀ := he 0
    have h₁ := he 1
    simp only [hf,Polynomial.eval_zero,powerDisk,zero_pow hd.ne',one_pow,mul_zero,add_zero,mul_one] at h₀ h₁
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') Complex.I_ne_zero
    linear_combination h₀ - h₁
  exact (Polynomial.finite_setOf_isRoot h).subset fun z hz => (he z).trans (sub_eq_zero.mpr hz)

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection

namespace ZilberPink.Coordinates.Variation

open Set Filter AffineLine Energy.Hermitian Energy.Hermitian.EndCover
open ProjectiveModel.CurveProjection ProjectiveModel.CurveProjection.LinePatches
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {F : Finset ℂ} (G : B.M.CurveProjection F)

def EntireEnd (g : ℂ → B.X) : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, ∃ U ∈ 𝓝[≠] (0:ℂ), ∃ T : ℝ, ∀ H ≥ T, ∀ E : Finset B.X,
    (∀ x ∈ E, V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k ∧ ∃ t ∈ U, g t = x) →
      (E.card:ℝ) ≤ H^c

def EntireCount : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, ∃ T : ℝ, ∀ H ≥ T, ∀ E : Finset B.X,
    (∀ x ∈ E, V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k) → (E.card:ℝ) ≤ H^c

private theorem counts_union {X I : Type} [Finite I] (P : I → ℝ → X → Prop) {c : ℕ}
    (h : ∀ i, ∀ᶠ H in atTop, ∀ E : Finset X, (∀ x ∈ E, P i H x) → (E.card:ℝ) ≤ H^c) :
    ∀ᶠ H in atTop, ∀ E : Finset X, (∀ x ∈ E, ∃ i, P i H x) → (E.card:ℝ) ≤ H^(c+1) := by
  classical
  letI := Fintype.ofFinite I
  filter_upwards [eventually_all.mpr h,eventually_ge_atTop (Fintype.card I:ℝ)] with H hH hI E hE
  let S := fun i => E.filter (P i H)
  have hu : E ⊆ Finset.univ.biUnion S := by
    intro x hx
    obtain ⟨i,hi⟩ := hE x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  have ht (i : I) : ((S i).card:ℝ) ≤ H^c := hH i _ (fun _ hx => (Finset.mem_filter.mp hx).2)
  calc
    _ ≤ ∑ i, ((S i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hu).trans Finset.card_biUnion_le
    _ ≤ Fintype.card I * H^c := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
    _ ≤ _ := by rw [pow_succ'];exact mul_le_mul_of_nonneg_right hI (pow_nonneg ((Nat.cast_nonneg _).trans hI) _)

private def nearEnd (i : Bool) (p : ℂ) (s H : ℝ) (k : ℕ) (x : B.X) : Prop :=
  V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k ∧ ∃ t : ℂ,
    ‖t-p‖ < s ∧ t ≠ p ∧ coord (G.f x) = coordinate i t

private theorem end_estimate
    (h : ∀ g : ℂ → B.X, (∀ t ∈ finiteEnd 0 1, B.M.HolomorphicCurveAt g t) →
      (∀ x, {t ∈ finiteEnd 0 1 | g t = x}.Finite) → V.EntireEnd g)
    (i : Bool) (p : ℂ) :
    ∃ c : ℕ, ∀ k : ℕ, ∃ s : ℝ, 0 < s ∧ ∀ᶠ H in atTop, ∀ E : Finset B.X,
      (∀ x ∈ E, nearEnd V G i p s H k x) → (E.card:ℝ) ≤ H^c := by
  classical
  obtain ⟨I,hI,g,R,d,hR,hd,he,ha,hb⟩ := G.exists_power_branches (coordinate_generic F i p)
  letI := hI
  have hf (j : I) (x : B.X) : {t ∈ finiteEnd 0 1 | g j t = x}.Finite := by
    apply (finite_power_fiber (p:=p) hR hd (coordinate i (coord (G.f x)))).subset
    rintro t ⟨ht,hx⟩
    change powerDisk p R d t = coordinate i (coord (G.f x))
    rw [←hx,he j t ht]
    cases i <;> simp [coordinate]
  choose c hc using fun j => h (g j) (ha j) (hf j)
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨C+1,fun k => ?_⟩
  choose U hU T hT using fun j => hc j k
  have hu : {z : ℂ | ∀ j, z ∈ U j} ∈ 𝓝[≠] (0:ℂ) := eventually_all.mpr hU
  obtain ⟨s,hs,ht⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hb _ hu))
  let P := fun j (H : ℝ) x => V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k ∧
    ∃ t ∈ U j, g j t = x
  have hP (j : I) : ∀ᶠ H in atTop, ∀ E : Finset B.X, (∀ x ∈ E, P j H x) → (E.card:ℝ) ≤ H^C := by
    filter_upwards [eventually_ge_atTop (T j),eventually_ge_atTop (1:ℝ)] with H hH h₁ E hE
    exact (hT j H hH E hE).trans (pow_le_pow_right₀ h₁ (hC j))
  refine ⟨s,hs,?_⟩
  filter_upwards [counts_union P hP] with H hbound E hE
  refine hbound E fun x hx => ?_
  obtain ⟨hl,hc',t,hnear,hn,he'⟩ := hE x hx
  obtain ⟨j,z,hz,_,_,hx'⟩ := ht (by simpa [Metric.mem_ball,dist_eq_norm] using hnear) hn x he'
  exact ⟨j,hl,hc',z,hz j,hx'⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation

open Set Filter AffineLine Energy.Hermitian ProjectiveModel.CurveProjection
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {F : Finset ℂ} (G : B.M.CurveProjection F)

private theorem proper_projection : IsProperMap G.regular.onPoints := by
  letI := (model F).pathConnected_points
  let w : (model F).Points := Classical.arbitrary _
  have h (z : (model F).Points) :
      (G.regular.onPoints ⁻¹' {z}).ncard = (G.regular.onPoints ⁻¹' {w}).ncard := by
    let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z w)
    have he := Nat.card_congr (Equiv.ofBijective (G.cover.monodromy γ) (G.cover.monodromy_bijective γ))
    simpa only [Nat.card_coe_set_eq] using he
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨G.cover.continuous,Energy.Characters.Equation.closed_constant_fibers G.cover.isLocalHomeomorph
      (fun z => ⟨G.finite z,h z⟩),fun z => (G.finite z).isCompact⟩

private theorem closed_core (s : Option F → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ K : Set B.M.Points, IsCompact K ∧ ∀ x, ‖coord (G.f x)‖ ≤ (s none)⁻¹ →
      (∀ a : F, s (some a) ≤ ‖coord (G.f x)-a.val‖) → B.M.point x ∈ K := by
  let D := {z : ℂ | ‖z‖ ≤ (s none)⁻¹ ∧ ∀ a : F, s (some a) ≤ ‖z-a.val‖}
  have hD : D ⊆ PathCover.punctured F := by
    intro z hz hm
    have h : s (some ⟨z,hm⟩) ≤ ‖z-z‖ := hz.2 ⟨z,hm⟩
    rw [sub_self,norm_zero] at h
    exact (hs _).not_ge h
  have hc : IsCompact D := by
    apply (isCompact_closedBall (0:ℂ) (s none)⁻¹).of_isClosed_subset _ (fun z h => mem_closedBall_zero_iff.mpr h.1)
    unfold D
    simp only [setOf_and,setOf_forall]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun a =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  let f : D → (model F).Points := fun z => classicalLine F ⟨z.val,hD z.property⟩
  have hf : Continuous f := (classicalLine F).continuous.comp (continuous_subtype_val.subtype_mk _)
  letI := isCompact_iff_compactSpace.mp hc
  exact ⟨_,(proper_projection G).isCompact_preimage (isCompact_range hf),
    fun x h₁ h₂ => ⟨⟨coord (G.f x),h₁,h₂⟩,rfl⟩⟩

private theorem core_estimate (hd : sdim (whole B.X) = 1) (K : Set B.M.Points) (hK : IsCompact K) (k : ℕ) :
    ∀ᶠ H : ℝ in atTop, ∀ E : Finset B.X, (∀ x ∈ E, B.M.point x ∈ K ∧
      V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k) → (E.card:ℝ) ≤ H^2 := by
  let ε : ℝ := 1/((k:ℝ)+1)
  obtain ⟨A,hA,ha⟩ := (V.local_count_cost hd).subpower K hK ε (by unfold ε;positivity)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (1:ℝ)] with H hH h₁ E hE
  obtain ⟨hs,ht⟩ := ha (H^k) (one_le_pow₀ h₁)
  have hc := Set.ncard_le_ncard (s:=(E:Set B.X)) hE hs
  rw [ncard_coe_finset] at hc
  refine (Nat.cast_le.mpr hc).trans (ht.trans ?_)
  rw [pow_two]
  refine mul_le_mul hH ?_ (by positivity) (by linarith)
  rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ H)]
  calc
    _ ≤ H^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by
      unfold ε
      rw [mul_one_div,div_le_one (by positivity)]
      exact le_add_of_nonneg_right zero_le_one)
    _ = _ := Real.rpow_one H

private def endCenter : Option F → Bool × ℂ
  | none => (true,0)
  | some a => (false,a.val)

include G in
/-- Disk bounds suffice on holomorphic disks with finite fibers.
No arithmeticity of the projection is used. -/
theorem entireCount_of_disks
    (h : ∀ g : ℂ → B.X, (∀ t ∈ finiteEnd 0 1, B.M.HolomorphicCurveAt g t) →
      (∀ x, {t ∈ finiteEnd 0 1 | g t = x}.Finite) → V.EntireEnd g) : V.EntireCount := by
  classical
  choose c hc using fun e : Option F => end_estimate V G h (endCenter e).1 (endCenter e).2
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨max C 2 + 1,fun k => ?_⟩
  choose s hs ht using fun e => hc e k
  obtain ⟨K,hK,he⟩ := closed_core G s hs
  have hd : sdim (whole B.X) = 1 := by simp only [sdim,← G.smooth.eq_height,Nat.cast_one]
  let P : Option (Option F) → ℝ → B.X → Prop
    | none,H,x => B.M.point x ∈ K ∧ V.highOrbitLoss x ∧ (V.lossCost x:ℝ) ≤ H^k
    | some e,H,x => nearEnd V G (endCenter e).1 (endCenter e).2 (s e) H k x
  have hP (i) : ∀ᶠ H in atTop, ∀ E : Finset B.X, (∀ x ∈ E, P i H x) → (E.card:ℝ) ≤ H^(max C 2) := by
    cases i with
    | none =>
      filter_upwards [core_estimate V hd K hK k,eventually_ge_atTop (1:ℝ)] with H hb h₁ E hE
      exact (hb E hE).trans (pow_le_pow_right₀ h₁ (le_max_right ..))
    | some e =>
      filter_upwards [ht e,eventually_ge_atTop (1:ℝ)] with H hb h₁ E hE
      exact (hb E hE).trans (pow_le_pow_right₀ h₁ ((hC e).trans (le_max_left ..)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (counts_union P hP)
  refine ⟨T,fun H hH E hE => hT H hH E fun x hx => ?_⟩
  obtain ⟨hl,hv⟩ := hE x hx
  let z := coord (G.f x)
  by_cases hn : ‖z‖ ≤ (s none)⁻¹
  · by_cases hm : ∀ a : F, s (some a) ≤ ‖z-a.val‖
    · exact ⟨none,he x hn hm,hl,hv⟩
    push Not at hm
    obtain ⟨a,ha⟩ := hm
    exact ⟨some (some a),hl,hv,z,ha,fun he => coord_notMem (G.f x) ((show (a:ℂ) = coord (G.f x) from he.symm) ▸ a.property),rfl⟩
  have hpos := (inv_pos.mpr (hs none)).trans (lt_of_not_ge hn)
  refine ⟨some none,hl,hv,z⁻¹,?_,?_,(inv_inv _).symm⟩
  · change ‖z⁻¹-0‖ < s none
    rw [sub_zero,norm_inv,inv_lt_comm₀ hpos (hs none)]
    exact lt_of_not_ge hn
  exact inv_ne_zero (norm_pos_iff.mp hpos)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def SubpowerCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 1 ≤ H →
    let S := {y | V.highOrbitLoss y ∧ (V.lossCost y:ℝ) ≤ H}
    S.Finite ∧ (S.ncard:ℝ) ≤ A*H^ε

theorem subpowerCount_of_entire (h : V.EntireCount) : V.SubpowerCount := by
  obtain ⟨C,h⟩ := h
  apply ProjectiveModel.subpower_of_card_bounds (C:=C)
  intro k
  obtain ⟨b,hb⟩ := h k
  refine ⟨max 1 b,le_max_left ..,fun H hH E hE => ?_⟩
  have hH' := (le_max_left _ _).trans hH
  exact (hb H ((le_max_right _ _).trans hH) E hE).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hH') _) (le_max_left ..))

/-- Pullback along an embedded cofinite curve surjecting on the
fundamental group preserves the cost of any loss-two certificate. -/
theorem lossCost_surjectiveCurve (A : B.M.SurjectiveCurve) (hp : V.data.p (whole B.X) ≤ 1)
    (y : A.C.X) : (V.pullback A.regular).lossCost y = V.lossCost (A.f y) := by
  have hg := V.group_eq_of_full_period B.smooth (V.period_surjectiveCurve_full B.smooth A hp)
  have hd := V.domain_eq_smooth B.smooth (le_whole _) hg
  unfold lossCost
  rw [(V.pullback_ranks A.regular B.smooth _).2,hd]
  rfl

theorem subpowerCount_of_surjective (hd : sdim (whole B.X) ≤ 1)
    (h : ∀ A : B.M.SurjectiveCurve, (V.pullback A.regular).SubpowerCount) :
    V.SubpowerCount := by
  classical
  intro ε hε
  rcases subsingleton_or_nontrivial B.X with he|he
  · letI := he
    refine ⟨1,zero_lt_one,fun H hH => ?_⟩
    intro S
    have hs : S.Subsingleton := fun _ _ _ _ => Subsingleton.elim ..
    refine ⟨hs.finite,?_⟩
    rw [one_mul]
    exact le_trans (by exact_mod_cast ncard_le_one_of_subsingleton S) (Real.one_le_rpow hH hε.le)
  letI := he
  obtain ⟨A,ha,hb,_⟩ := B.M.exists_embedded_surjective_curve B.smooth
  let W := V.pullback A.regular
  let R := (range A.f)ᶜ
  have hr : R.Finite := ProjectiveModel.SurjectiveCurve.cofinite_of_embedding B.M A hd ha.injective hb
  have hp := (V.period_le_sdim (whole B.X)).trans hd
  obtain ⟨C,hC,ht⟩ := h A ε hε
  refine ⟨C+R.ncard,by positivity,fun H hH => ?_⟩
  intro S
  let T := {y | W.highOrbitLoss y ∧ (W.lossCost y:ℝ) ≤ H}
  obtain ⟨hf,hc⟩ := ht H hH
  have hu : S ⊆ A.f '' T ∪ R := by
    rintro x ⟨hx,hx'⟩
    by_cases he : x ∈ range A.f
    swap
    · exact .inr he
    obtain ⟨y,rfl⟩ := he
    refine .inl ⟨y,⟨?_,?_⟩,rfl⟩
    · rw [highOrbitLoss,W.domain_point]
      change y ∈ (V.pullback A.regular).exceptionalPoints
      rw [V.exceptionalPoints_surjectiveCurve B.smooth A hp]
      simpa only [exceptionalPoints,highOrbitLoss,mem_preimage,mem_setOf_eq,V.domain_point] using hx
    · rwa [V.lossCost_surjectiveCurve A hp]
  have hx : (A.f '' T ∪ R).Finite := (hf.image A.f).union hr
  have hg : S.ncard ≤ T.ncard + R.ncard :=
    (ncard_le_ncard hu hx).trans ((ncard_union_le ..).trans (Nat.add_le_add_right (ncard_image_le hf) _))
  refine ⟨hx.subset hu,?_⟩
  rw [add_mul]
  have hh : (S.ncard:ℝ) ≤ (T.ncard:ℝ) + R.ncard := by exact_mod_cast hg
  exact hh.trans (add_le_add hc (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hH hε.le)))

end
end ZilberPink.Coordinates.Variation
