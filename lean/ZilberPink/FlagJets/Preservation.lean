import ZilberPink.FlagJets.Principal
import ZilberPink.OrbitLoss.Filtration

/-!
# Tests of field membership and filtration preservation

## Field and germ comparisons from one finite jet

We assume that the flags on straight lines satisfy the bounded
equation of `InChart`. Only the values of finitely many derivatives
on a polynomial arc are compared. A field map need not be continuous.
-/

namespace ZilberPink.Coordinates.FlagJets

open Filter
open scoped Topology
noncomputable section

variable {d r b N : ℕ} {a : Fin r → ℤ} {F G : Vec d → Mat r}

/-- Analytic flag coordinates satisfying the line bound in every direction. -/
structure OnLines (a : Fin r → ℤ) (b : ℕ) (F : Vec d → Mat r) : Prop where
  analytic : ∀ i j, AnalyticAt ℂ (fun u => F u i j) 0
  line : ∀ v : Vec d, InChart a b (fun t => F (t • v))

def arcJet (N : ℕ) (F : Vec d → Mat r) (i j : Fin r) (k : ℕ) :=
  iteratedDeriv k (fun t => F (arc d N t) i j) 0

def rayJet (F : Vec d → Mat r) (v : Vec d) (i j : Fin r) (k : ℕ) :=
  iteratedDeriv k (fun t : ℂ => F (t • v) i j) 0

theorem arc_tendsto (d N : ℕ) : Tendsto (arc d N) (𝓝 0) (𝓝 0) := by
  simpa only [arc_zero] using (arc_analytic d N 0).continuousAt.tendsto

theorem arcJet_eq (h : F ∘ arc d N =ᶠ[𝓝 0] G ∘ arc d N) (i j : Fin r) (k : ℕ) :
    arcJet N F i j k = arcJet N G i j k := by
  have he : (fun t => F (arc d N t) i j) =ᶠ[𝓝 0] (fun t => G (arc d N t) i j) :=
    h.mono fun _ ht => congrArg (fun T => T i j) ht
  exact he.iteratedDeriv_eq k


/-- The homogeneous Taylor term has coefficients in K as soon
as the derivatives of that order in K-directions belong to K. -/
theorem taylor_of_rays (K : IntermediateField ℚ ℂ) (i j : Fin r) (n : ℕ)
    (ha : AnalyticAt ℂ (fun u => F u i j) 0)
    (hr : ∀ v, (∀ l, v l ∈ K) → rayJet F v i j n ∈ K) :
    ∃ P : MvPolynomial (Fin d) ℂ, P.totalDegree ≤ n ∧ (∀ a, P.coeff a ∈ K) ∧
      ∀ v, rayJet F v i j n = (n.factorial : ℂ) * MvPolynomial.eval v P := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨P, hP, he⟩ := Jets.bounded_diagonal n (s n)
  have hv (v : Vec d) : rayJet F v i j n = (n.factorial : ℂ) * MvPolynomial.eval v P :=
    (Jets.line_derivative hs n v).trans (congrArg ((n.factorial : ℂ) * ·) (he v))
  refine ⟨P, hP, ?_, hv⟩
  intro a
  apply AffineTest.mem_field_of_fixed K
  intro σ hσ
  have hm : MvPolynomial.map σ.toRingHom P = P := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℂ)))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro v hh
    have hk (l) : v l ∈ K := by
      obtain ⟨u, hu⟩ := hh l (Set.mem_univ l)
      rw [← hu]
      exact intCast_mem K u
    have heq : σ.toRingHom ∘ v = v := funext fun l => hσ _ (hk l)
    have ht := hσ _ (hr v hk)
    rw [hv, map_mul, map_natCast] at ht
    have h := MvPolynomial.map_eval σ.toRingHom v P
    rw [heq] at h
    rw [← h]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) ht
  simpa only [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff a) hm

variable (h : Determines a b N) (hf : OnLines a b F) (hg : OnLines a b G)
include h hf

theorem Determines.field_of_arc (K : IntermediateField ℚ ℂ) (i j : Fin r)
    (hs : ∀ k ≤ length d N, arcJet N F i j k ∈ K) {v : Vec d} (hv : ∀ i, v i ∈ K) (k : ℕ) :
    rayJet F v i j k ∈ K :=
  h.mem (hf.line v) K i j (fun _ hn => line_mem (hf.analytic i j) K.toSubfield hs hv hn.le) k

include hg

theorem Determines.map_of_arc (σ : ℂ →+* ℂ) (i j : Fin r)
    (hs : ∀ k ≤ length d N, σ (arcJet N F i j k) = arcJet N G i j k) (v : Vec d) (k : ℕ) :
    σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k :=
  h.map (hf.line v) (hg.line (σ ∘ v)) σ i j
    (fun _ hn => line_map (hf.analytic i j) (hg.analytic i j) σ hs v hn.le) k

theorem Determines.germ_iff :
    F =ᶠ[𝓝 0] G ↔ ∀ i j k, k ≤ length d N → arcJet N F i j k = arcJet N G i j k := by
  constructor
  · exact fun he i j k _ => arcJet_eq (he.comp_tendsto (arc_tendsto d N)) i j k
  intro he
  have hv (v : Vec d) : (fun t : ℂ => F (t • v)) =ᶠ[𝓝 0] (fun t => G (t • v)) :=
    h.eq (hf.line v) (hg.line v) fun i j k _ => h.map_of_arc hf hg (RingHom.id ℂ) i j (he i j) v k
  have hc (i j : Fin r) : ∀ᶠ u in 𝓝 0, F u i j = G u i j := by
    have ht := OrbitDescent.Jet.germ_of_directions ((hf.analytic i j).sub (hg.analytic i j))
      (fun v _ => (hv v).mono fun _ heq => sub_eq_zero.mpr (congrArg (fun T => T i j) heq))
    exact ht.mono fun _ ha => sub_eq_zero.mp ha
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hc i)] with u hu
  exact Matrix.ext hu

end
end ZilberPink.Coordinates.FlagJets

/-!
## Testing a constant endomorphism on one curve

In the flat marking at the center, compare lowering coordinates
relative to two initial frames. Any invertible endomorphism that
preserves the initial flag gives the second frame. Adding a scalar
multiple of the identity handles singular endomorphisms.
-/

namespace ZilberPink.Coordinates.FlagJets

open AffinePrincipal Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d N : ℕ} {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) r}
    {A C H : Mat r} {F G : Vec d → Mat r} {a : Fin r → ℤ}

theorem Normalized.onLines (h : Normalized V x C F) : OnLines V.label p.totalDegree F :=
  ⟨h.analytic, h.line⟩

private theorem steps (hA : A.det ≠ 0) :
    A ∈ parabolicSpace a H ↔ ∀ q, A.mulVec '' step a H q = step a H q := by
  constructor
  · intro h q
    refine Subset.antisymm (image_subset_iff.mpr (h q)) fun y hy => ?_
    exact ⟨A⁻¹.mulVec y, OrbitLoss.parabolic_inv hA h q y hy, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]⟩
  exact fun h q v hv => (h q).subset (mem_image_of_mem _ hv)

private theorem preservation (hA : A.det ≠ 0) (hf : Normalized V x C F)
    (hg : Normalized V x (A * C) G) :
    ∀ᶠ u in 𝓝 0, A ∈ parabolicSpace V.label (V.H x (shift x u)) ↔ F u = G u := by
  filter_upwards [hf.flags, hg.flags] with u hu hv
  have he (q : ℤ) :
      step V.label ((A * C) * F u) q = A.mulVec '' step V.label (V.H x (shift x u)) q := by
    rw [mul_assoc, ← hu.2.2 q]
    exact columnSpace_mul ..
  rw [steps hA]
  constructor
  · intro h
    exact LowerGauge.eq_of_lower_step_eq hg.basis hu.1 hv.1 hu.2.1 hv.2.1
      (fun q => (he q).trans ((h q).trans (hv.2.2 q).symm))
  intro h q
  rw [← he q, h, hv.2.2 q]

/-- Invertible operators preserving the central flag admit both
normalized frames. Their equality through the indicated finite
order on the arc is necessary and sufficient for preservation. -/
theorem Determines.preserves_iff_jet (h : Determines V.label p.totalDegree N)
    (hA : A.det ≠ 0) (hf : Normalized V x C F) (hg : Normalized V x (A * C) G) :
    (model p).Near x (fun y => A ∈ parabolicSpace V.label (V.H x y)) ↔
      ∀ i j k, k ≤ length d N → arcJet N F i j k = arcJet N G i j k := by
  rw [near_iff_shift, ← h.germ_iff hf.onLines hg.onLines]
  exact eventually_congr (preservation hA hf hg)

private theorem preserves_of_invertible (h : Determines V.label p.totalDegree N) (hA : A.det ≠ 0)
    (hs : ∀ᶠ t in 𝓝 0, A ∈ parabolicSpace V.label (V.H x (shift x (arc d N t)))) :
    (model p).Near x (fun y => A ∈ parabolicSpace V.label (V.H x y)) := by
  let C := V.H x x
  have hc : C.det ≠ 0 := (V.polarized x x (V.covers x)).basis
  have hp : A ∈ parabolicSpace V.label C := by
    simpa only [arc_zero, shift_zero] using hs.self_of_nhds
  obtain ⟨F, hf⟩ := exists_normalized V x hc (fun _ => rfl)
  have hd : (A * C).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hA hc
  obtain ⟨G, hg⟩ := exists_normalized V x hd (fun q => (columnSpace_mul ..).trans ((steps hA).mp hp q))
  apply (h.preserves_iff_jet hA hf hg).mpr
  have he : F ∘ arc d N =ᶠ[𝓝 0] G ∘ arc d N := by
    filter_upwards [hs, (arc_tendsto d N).eventually (preservation hA hf hg)] with _ ht hu
    exact hu.mp ht
  exact fun i j k _ => arcJet_eq he i j k

/-- The exponent pattern is independent of the center and of the
matrix, and works for all systems with these labels on this open. -/
theorem Determines.preserves_iff_arc (h : Determines V.label p.totalDegree N) (A : Mat r) :
    (model p).Near x (fun y => A ∈ parabolicSpace V.label (V.H x y)) ↔
      ∀ᶠ t in 𝓝 0, A ∈ parabolicSpace V.label (V.H x (shift x (arc d N t))) := by
  constructor
  · intro he
    exact (arc_tendsto d N).eventually ((near_iff_shift x _).mp he)
  intro hs
  have hc : ContinuousAt (fun z : ℂ => (1 + z • A).det) 0 := by fun_prop
  have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z, hz, hd⟩ := (ht.and ((hc.eventually_ne
    (show (1 + (0 : ℂ) • A).det ≠ 0 by simp)).filter_mono nhdsWithin_le_nhds)).exists
  have he (B : Mat r) :
      1 + z • A ∈ parabolicSpace V.label B ↔ A ∈ parabolicSpace V.label B := by
    have h₁ : 1 ∈ parabolicSpace V.label B := fun _ _ hv => by rwa [one_mulVec]
    let L := parabolicSpace V.label B
    constructor
    · intro hm
      have h' := L.smul_mem z⁻¹ (L.sub_mem hm h₁)
      simpa only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hz, one_smul] using h'
    exact fun hm => L.add_mem h₁ (L.smul_mem z hm)
  exact (preserves_of_invertible h hd (hs.mono fun _ hu => (he _).mpr hu)).mono
    fun _ hu => (he _).mp hu

end
end ZilberPink.Coordinates.FlagJets
