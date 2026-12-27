import ZilberPink.TernaryComparison.Branches
import ZilberPink.TernaryComparison.Sections

/-!
# Continuing a ternary match along the lifted graph

The filtration equations continue along paths even through a stationary
period. After projection and determinant normalization they give the
paired group equations used by `localAction_pair`.
-/

/-! Analytic comparison along two loops with a common parameter. The
parameter need not be a coordinate in the source or in the target. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter unitInterval
open scoped Topology Matrix.Norms.Frobenius
open private zero_germ_near from ZilberPink.SpinLoopReturn
noncomputable section

variable {D E' : Set ℂ} {r q : ℕ} {A U : ℂ → Mat r} {B V : ℂ → Mat q}
    {x : D} {y : E'} {a : ℂ}

theorem paired_return_parameter {f : Mat r → Mat q → ℂ}
    (hf : ∀ {z : ℂ} {G : ℂ → Mat r} {H : ℂ → Mat q}, AnalyticAt ℂ G z → AnalyticAt ℂ H z →
      AnalyticAt ℂ (fun t => f (G t) (H t)) z)
    (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B E') (γ : Path x x) (δ : Path y y)
    (ξ : Path a a) (K : ℂ → ℂ) (hK : ∀ s, AnalyticAt ℂ K (ξ s) ∧ K (ξ s) = (γ s).val)
    (L : I → ℂ → ℂ) (hL : ∀ r, AnalyticAt ℂ (L r) (ξ r) ∧ L r (ξ r) = (δ r).val ∧
      ∀ᶠ s in 𝓝 r, L r =ᶠ[𝓝 (ξ s)] L s)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hv : ∀ᶠ t in 𝓝 y.val, LinearAt B V t)
    (hd : (U x.val).det ≠ 0) (he : (V y.val).det ≠ 0) (h : ∀ᶠ t in 𝓝 a, f (U (K t)) (V (L 0 t)) = 0) :
    ∀ᶠ t in 𝓝 a, f (U (K t) * returnMatrix A γ (U x.val)) (V (L 1 t) * returnMatrix B δ (V y.val)) = 0 := by
  obtain ⟨u, hU, h₀, _⟩ := (linearTable ha).transport.continuation γ (U x.val)
  obtain ⟨v, hV, h₁, _⟩ := (linearTable hb).transport.continuation δ (V y.val)
  let E := fun s : I => ∃ (G : ℂ → Mat r) (H : ℂ → Mat q), G (γ s).val = u s ∧ H (δ s).val = v s ∧
    (∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) ∧ (∀ᶠ t in 𝓝 (δ s).val, LinearAt B H t) ∧
    ∀ᶠ t in 𝓝 (ξ s), f (G (K t)) (H (L s t)) = 0
  have iff' (s : I) (G : ℂ → Mat r) (H : ℂ → Mat q) (hg : G (γ s).val = u s) (hh : H (δ s).val = v s)
      (hG : ∀ᶠ t in 𝓝 (γ s).val, LinearAt A G t) (hH : ∀ᶠ t in 𝓝 (δ s).val, LinearAt B H t) :
      E s ↔ ∀ᶠ t in 𝓝 (ξ s), f (G (K t)) (H (L s t)) = 0 := by
    refine ⟨?_, fun h => ⟨G, H, hg, hh, hG, hH, h⟩⟩
    rintro ⟨G', H', hg', hh', hG', hH', hk⟩
    have hp : Tendsto K (𝓝 (ξ s)) (𝓝 (γ s).val) := (hK s).2 ▸ (hK s).1.continuousAt.tendsto
    have hl : Tendsto (L s) (𝓝 (ξ s)) (𝓝 (δ s).val) := (hL s).2.1 ▸ (hL s).1.continuousAt.tendsto
    filter_upwards [hp.eventually (linear_eq_germ (ha _ (γ s).property) hG hG' (hg.trans hg'.symm)),
      hl.eventually (linear_eq_germ (hb _ (δ s).property) hH hH' (hh.trans hh'.symm)), hk] with t ht ht' ht''
    rwa [ht, ht']
  have hE : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨G, hG, hg⟩ := hU s
    obtain ⟨H, hH, hh⟩ := hV s
    have ht := (continuous_subtype_val.comp γ.continuous).tendsto s
    filter_upwards [hg, hh, ht.eventually (eventually_eventually_nhds.mpr hG),
      ((continuous_subtype_val.comp δ.continuous).tendsto s).eventually (eventually_eventually_nhds.mpr hH), (hL s).2.2,
      (ξ.continuous.tendsto s).eventually (zero_germ_near (hf ((analytic_of_linear hG).comp_of_eq (hK s).1 (hK s).2)
        ((analytic_of_linear hH).comp_of_eq (hL s).1 (hL s).2.1)))] with t a b c d l e
    have ht' : (∀ᶠ u in 𝓝 (ξ t), f (G (K u)) (H (L t u)) = 0) ↔
        (∀ᶠ u in 𝓝 (ξ t), f (G (K u)) (H (L s u)) = 0) :=
      eventually_congr (l.mono fun _ h => by rw [h])
    exact propext ((iff' t G H a.symm b.symm c d).trans
      ((ht'.trans e).trans (iff' s G H hg.self_of_nhds.symm hh.self_of_nhds.symm hG hH).symm))
  have hstart : E 0 := by unfold E; rw [γ.source, δ.source, ξ.source, h₀, h₁]; exact ⟨U, V, rfl, rfl, hu, hv, h⟩
  have hend := (hE.apply_eq_of_preconnectedSpace 0 1) ▸ hstart
  have ht := iff' 1
  rw [γ.target, δ.target, ξ.target] at ht
  apply (ht (fun t => U t * returnMatrix A γ (U x.val)) (fun t => V t * returnMatrix B δ (V y.val)) ?_ ?_ ?_ ?_).mp hend
  · dsimp only
    rw [returnMatrix_eq (fun s => ha _ (γ s).property) hU h₀, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
  · dsimp only
    rw [returnMatrix_eq (fun s => hb _ (δ s).property) hV h₁, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]
  · exact hu.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)
  exact hv.mono fun _ h => (h.mul_const _).congr_deriv (mul_assoc ..)

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Continuation of a comparison between distinct ternary blocks

Both marked points may be stationary. Continue the filtering equations
along a common parameter, including paths with critical projections.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
open private entry analytic_entry entry_iff from ZilberPink.TernaryRigidity.Returns
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {b y : punctured P}
    {q p : PlaneBranch.Poly} {a : ℂ} {f : ℂ → ℂ}
    {A F G : ℂ → Mat r} {W : Variation (model P) r}

private theorem bridge_parameter (ha : AnalyticOnNhd ℂ A (punctured P))
    (hx : ∀ᶠ t in 𝓝 b.val, LinearAt A F t ∧ (F t).det ≠ 0)
    (hy : ∀ᶠ t in 𝓝 y.val, LinearAt A G t ∧ (G t).det ≠ 0)
    {z : ℂ} {K : ℂ → ℂ} (hf : PlaneBranch.Branch q z a f) (R : Mat r) (B : Fin r → Fin r → Prop)
    (hm : ∀ᶠ t in 𝓝[≠] z, ∀ i j, B i j → Cross.bridge F G R (K t) (MvPolynomial.eval ![t, f t] p) i j = 0)
    {γ : Path b b} {δ : Path y y} {ξ : Path z z} {ν : Path a a}
    (hK : ∀ s, AnalyticAt ℂ K (ξ s) ∧ K (ξ s) = (γ s).val)
    (hpath : ∀ s, MvPolynomial.eval ![ξ s, ν s] q = 0 ∧
      MvPolynomial.eval ![ξ s, ν s] (MvPolynomial.pderiv 1 q) ≠ 0 ∧
      (δ s).val = MvPolynomial.eval ![ξ s, ν s] p)
    (hu : (returnMatrix A γ (F b.val)).det ≠ 0) :
    ∀ᶠ t in 𝓝 z, ∀ i j, B i j →
      Cross.bridge F G (returnMatrix A δ (G y.val)*R*(returnMatrix A γ (F b.val))⁻¹)
        (K t) (MvPolynomial.eval ![t, f t] p) i j = 0 := by
  obtain ⟨L, hL, hn⟩ := PlaneBranch.continuation ξ.continuous
    ν.continuous (fun s => (hpath s).1) (fun s => (hpath s).2.1)
  let U s t := MvPolynomial.eval ![t, L s t] p
  have hU (s) : AnalyticAt ℂ (U s) (ξ s) ∧ U s (ξ s) = (δ s).val ∧
      ∀ᶠ t in 𝓝 s, U s =ᶠ[𝓝 (ξ t)] U t := by
    refine ⟨analytic_eval_branch (hL s).analytic p, ?_, ?_⟩
    · change MvPolynomial.eval ![_, L s (ξ s)] p = _
      rw [(hL s).value, (hpath s).2.2]
    filter_upwards [hn s] with t ht
    exact ht.mono fun z he => by simp only [U, he]
  have h₀ : PlaneBranch.Branch q z a (L 0) := by
    simpa only [Path.source] using hL 0
  have h₁ : PlaneBranch.Branch q z a (L 1) := by
    simpa only [Path.target] using hL 1
  have hs := (hpath 0).2.1
  rw [Path.source, Path.source] at hs
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : B i j
  swap
  · exact .of_forall fun _ h => (hij h).elim
  have h₀' : AnalyticAt ℂ K z ∧ K z = b.val := by simpa only [Path.source] using hK 0
  have ht : Tendsto K (𝓝 z) (𝓝 b.val) := h₀'.2 ▸ h₀'.1.continuousAt.tendsto
  have hzero : ∀ᶠ t in 𝓝[≠] z, entry R i j (F (K t)) (G (U 0 t)) = 0 := by
    filter_upwards [hm, (h₀.unique hf hs).filter_mono nhdsWithin_le_nhds,
      (ht.eventually hx).filter_mono nhdsWithin_le_nhds] with t ht he hv
    rw [entry_iff hv.2]
    simpa only [Cross.bridge, U, he] using ht i j hij
  have he : U 0 z = y.val := by simpa only [Path.source] using (hU 0).2.1
  have hv : AnalyticAt ℂ (U 0) z := by simpa only [Path.source] using (hU 0).1
  have hF := hx.mono fun _ h => h.1
  have hG := hy.mono fun _ h => h.1
  have hg := (analytic_entry R i j ((analytic_of_linear hF).comp_of_eq h₀'.1 h₀'.2)
    ((analytic_of_linear hG).comp_of_eq hv he)).eventually_eq_zero_or_eventually_ne_zero
  have hp := paired_return_parameter (f := entry R i j) (fun h k => analytic_entry R i j h k)
    ha ha γ δ ξ K hK U hU hF hG hx.self_of_nhds.2 hy.self_of_nhds.2 (hg.resolve_right hzero.frequently)
  filter_upwards [hp, h₁.unique hf hs, ht.eventually hx] with t ht he hv _
  rw [entry_iff (by rw [det_mul]; exact mul_ne_zero hv.2 hu), Matrix.mul_inv_rev] at ht
  simpa only [Cross.bridge, U, he, mul_assoc] using ht

private theorem FramedAt.cross_filtered {i j : Space P} {s t : ℂ} (hx : FramedAt W i A F t)
    (hy : FramedAt W j A G s) (T : Mat r) :
    FilteredLine.upper W.label (Cross.bridge F G T t s) ↔
      ∀ p, Set.MapsTo T.mulVec (step W.label (W.H i (PlaneVariation.line P t)) p)
        (step W.label (W.H j (PlaneVariation.line P s)) p) := by
  let K (z : ℂ) := if z = 0 then F t else G s
  have h₀ : K 0 = F t := if_pos rfl
  have h₁ : K 1 = G s := if_neg one_ne_zero
  have h := bridge_filtered (F := K) (t := 0) (s := 1) W.label (by rw [h₁]; exact hy.det) T
  simpa only [bridge, Cross.bridge, h₀, h₁, hx.site.2.2, hy.site.2.2] using h

namespace Block
variable {L T : Block r} {v w : ℂ → Vec 3} {R : RationalChange 3}

private theorem restrict_mul_insert (L T : Block r) (X Y : Mat r) (S : Mat 3) :
    BetweenBlocks.restrict L T (X * BetweenBlocks.insert L T S * Y) =
      T.proj.l X * S * L.proj.l Y := by
  simp only [MTQuotient.l_apply, BetweenBlocks.restrict, BetweenBlocks.insert, Matrix.mul_assoc]

/-- Project the two ordinary returns in their respective markings. Only the
source projection needs to respect its return to cancel the inverse. -/
theorem parameter_return {s : ℂ} {d : ℂ → ℂ} (hv : L.MovingGerm W (mark b) v b.val)
    {n : Fin 3 → ℤ} {K : ℂ → Mat 3}
    (hy : ∀ᶠ t in 𝓝[≠] s, T.Good W (mark y) n K w (MvPolynomial.eval ![t, f t] p))
    (hR : Cross.Similarity L.Q T.Q R) (hf : PlaneBranch.Branch q s a f)
    (hm : ∀ᶠ t in 𝓝 s, Cross.Match v w R.l (d t) (MvPolynomial.eval ![t, f t] p))
    {γ : Path b b} {δ : Path y y} {ξ : Path s s} {ν : Path a a}
    (hK : ∀ t, AnalyticAt ℂ d (ξ t) ∧ d (ξ t) = (γ t).val)
    (hpath : ∀ t, MvPolynomial.eval ![ξ t, ν t] q = 0 ∧
      MvPolynomial.eval ![ξ t, ν t] (MvPolynomial.pderiv 1 q) ≠ 0 ∧
      (δ t).val = MvPolynomial.eval ![ξ t, ν t] p)
    (hn : ∀ᶠ t in 𝓝[≠] s, d t ≠ b.val)
    (hS : L.proj.Respects (transB W γ).l) :
    ∃ c : ℂ, T.proj.l (transB W δ).l * R.l = c • (R.l * L.proj.l (transB W γ).l) := by
  obtain ⟨A, C, _, _, hd⟩ := W.exists_regular_realization
  let F := C.C (mark b)
  let G := C.C (mark y)
  have hs : ∀ᶠ t in 𝓝 b.val, FramedAt W (mark b) A F t :=
    (framedAt_near hd (mark b)).mono fun _ h => h.1
  have hs' : ∀ᶠ t in 𝓝 y.val, FramedAt W (mark y) A G t :=
    (framedAt_near hd (mark y)).mono fun _ h => h.1
  obtain ⟨m, H, hx⟩ := hv.2.2
  have h₀ : AnalyticAt ℂ d s ∧ d s = b.val := by simpa only [Path.source] using hK 0
  have h₁ : Tendsto d (𝓝 s) (𝓝 b.val) := h₀.2 ▸ h₀.1.continuousAt.tendsto
  have h₂ : Tendsto d (𝓝[≠] s) (𝓝[≠] b.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁.mono_left nhdsWithin_le_nhds, hn⟩
  let u t := MvPolynomial.eval ![t, f t] p
  have he : u s = y.val := by
    simpa only [u, hf.value, Path.source] using (hpath 0).2.2.symm
  have hft : Tendsto u (𝓝 s) (𝓝 y.val) := by
    have hu : ContinuousAt u s := (analytic_eval_branch hf.analytic p).continuousAt
    simpa only [he] using hu.tendsto
  let N := BetweenBlocks.insert L T R.l
  have hlocal : ∀ᶠ t in 𝓝[≠] s, FramedAt W (mark b) A F (d t) ∧ FramedAt W (mark y) A G (u t) ∧
      T.Good W (mark y) n K w (u t) ∧ Cross.Match v w R.l (d t) (u t) := by
    filter_upwards [((h₁.eventually hs).and (hft.eventually hs')).filter_mono nhdsWithin_le_nhds,
      hy, hm.filter_mono nhdsWithin_le_nhds] with t ht hu hv
    exact ⟨ht.1, ht.2, hu, hv⟩
  have hh : ∀ᶠ t in 𝓝[≠] s, FilteredLine.upper W.label (Cross.bridge F G N (d t) (u t)) := by
    filter_upwards [h₂.eventually hx, hlocal] with t hl h
    obtain ⟨ht, ht', hk, hm⟩ := h
    apply (ht.cross_filtered ht' N).mpr
    exact (BetweenBlocks.intertwines' hl hk hR hm).maps_step
      (W.polarized _ _ hl.2.1).basis (W.polarized _ _ hk.2.1).basis
  let X := (transB W γ).l
  let Y := (transB W δ).l
  have hX : X.det ≠ 0 := (transB W γ).det_left_ne_zero
  have ex : returnMatrix A γ (F b.val) = X := C.returnMatrix_eq_betti γ
  have ey : returnMatrix A δ (G y.val) = Y := C.returnMatrix_eq_betti δ
  have hp := bridge_parameter (fun _ h => C.analytic_connection h)
    (hs.mono fun _ h => ⟨h.linear, h.det⟩) (hs'.mono fun _ h => ⟨h.linear, h.det⟩)
    hf N (fun i j => W.label i < W.label j) hh hK hpath (ex.symm ▸ hX)
  rw [ex, ey] at hp
  let E := R.v * (T.proj.l Y * R.l * L.proj.l X⁻¹)
  have hr : ∀ᶠ t in 𝓝[≠] s, rayMatch v E (d t) (d t) := by
    filter_upwards [h₂.eventually hx, hlocal, hp.filter_mono nhdsWithin_le_nhds] with t hl h he
    obtain ⟨ht, ht', hk, hm⟩ := h
    dsimp only [E]
    rw [←restrict_mul_insert]
    exact (hm.reverse hl.2.2.2.nonzero).compose
      (BetweenBlocks.restricts' hl hk ((ht.cross_filtered ht' _).mp he 1))
  have hopen := h₀.1.eventually_constant_or_nhds_le_map_nhds
  rw [h₀.2] at hopen
  have ho : 𝓝 b.val ≤ Filter.map d (𝓝 s) := hopen.resolve_left fun h =>
    (h.filter_mono nhdsWithin_le_nhds).frequently hn
  have hr' : ∀ᶠ t in 𝓝 b.val, t ≠ b.val → rayMatch v E t t := by
    apply ho
    change ∀ᶠ t in 𝓝 s, d t ≠ b.val → rayMatch v E (d t) (d t)
    filter_upwards [eventually_nhdsWithin_iff.mp hr] with t ht hne
    exact ht (fun he => hne (he ▸ h₀.2))
  have hz := hr'.eventually_nhds
  obtain ⟨z, hz, hk, hn⟩ :=
    (hx.and ((hz.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hv := hz.2.2.2
  obtain ⟨c, hc⟩ := scalar_of_ray hv.polarized hv.shape hv.analytic hv.nonzero hv.highest hv.moving hv.null
    ((eventually_ne_nhds hn).mp hk)
  have hc' : T.proj.l Y * R.l * L.proj.l X⁻¹ = c • R.l := by
    simpa only [E, ←mul_assoc, R.lv, one_mul, mul_smul_comm, mul_one] using congrArg (R.l * ·) hc
  have hinv : L.proj.l X⁻¹ * L.proj.l X = 1 := by
    apply mul_eq_one_comm.mp
    change L.proj.Respects X at hS
    rw [←L.proj.l_mul hS, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), L.proj.l_one]
  refine ⟨c, ?_⟩
  change T.proj.l Y * R.l = c • (R.l * L.proj.l X)
  simpa only [mul_assoc, hinv, mul_one, smul_mul_assoc] using congrArg (· * L.proj.l X) hc'

end Block

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Removing the projective scalar -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {b y : punctured P}
    {q p : PlaneBranch.Poly} {a : ℂ} {f : ℂ → ℂ}
    {W : Variation (model P) r}

open HalfTurns Trace

/-- If a similarity conjugates two isometries up to scalar,
the scalar is a sign. The ternary determinant normalization cancels that sign. -/
private theorem normalize_cross {Q Q' : Square 3 ℚ} (hq : Q.det ≠ 0) {R : RationalChange 3}
    (hr : Cross.Similarity Q Q' R) {X Y : Mat 3}
    (hx : X.transpose * Q.map (algebraMap ℚ ℂ) * X = Q.map (algebraMap ℚ ℂ))
    (hy : Y.transpose * Q'.map (algebraMap ℚ ℂ) * Y = Q'.map (algebraMap ℚ ℂ))
    {c : ℂ} (he : Y * R.l = c • (R.l * X)) :
    normalize Y * R.l = R.l * normalize X := by
  obtain ⟨d, hd, hr⟩ := hr
  have h₁ : ∃ u v : Vec 3, pairing Q u v ≠ 0 := by
    by_contra! h
    have hq' : Q = 0 := by
      ext i j
      have hh := h (Pi.single i 1) (Pi.single j 1)
      simpa only [pairing_eq_dotProduct, mulVec_single_one, single_one_dotProduct,
        col_apply, Matrix.map_apply, map_eq_zero, Matrix.zero_apply] using hh
    rw [hq'] at hq
    exact hq (Matrix.det_zero ⟨0⟩)
  obtain ⟨u, v, huv⟩ := h₁
  have hX := (pairing_isometry_iff _ _ _).mpr hx
  have hY := (pairing_isometry_iff _ _ _).mpr hy
  have hc : c ^ 2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hd huv)
    have hh := congrArg (fun Z : Mat 3 => pairing Q' (Z.mulVec u) (Z.mulVec v)) he
    dsimp only at hh
    rw [←mulVec_mulVec, ←mulVec_mulVec, hY, hr, smul_mulVec, smul_mulVec,
      pairing_eq_dotProduct Q', mulVec_smul, smul_dotProduct, dotProduct_smul,
      ←pairing_eq_dotProduct, ←mulVec_mulVec, ←mulVec_mulVec, hr, hX] at hh
    simpa only [pow_two, mul_assoc, smul_eq_mul, one_mul] using hh.symm
  have hu : Y.det = c ^ 3 * X.det := by
    apply mul_right_cancel₀ R.det_left_ne_zero
    have hh := congrArg det he
    rw [det_mul, det_smul, Fintype.card_fin, det_mul, mul_comm R.l.det, ←mul_assoc] at hh
    exact hh
  have h : Y.det * c = X.det := by
    rw [hu, show c ^ 3 * X.det * c = (c ^ 2) ^ 2 * X.det by ring, hc, one_pow, one_mul]
  change (Y.det • Y) * R.l = R.l * (X.det • X)
  rw [smul_mul_assoc, he, smul_smul, h, mul_smul_comm]

namespace Supported
variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
  {J L : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s} {R : RationalChange 3}
  {v w : ℂ → Vec 3}
local notation "U" => D.moving.variation

private theorem rebase_loops (D : V.MonodromySplit (smooth P) z) (ι : ℚ_[2] →+* ℂ) (g : Loops b) :
    (D.rebase (mark b)).moving.variation.loopMatrices (classicalLine P) b g =
      D.moving.variation.loopMatrices (classicalLine P) b g := by
  rw [←onLine_eta _ _ ι, onLine_rebase]
  exact onLine_eta _ _ ι g

theorem normalized_power_of_returns (hB : Supported D J B) (hJ : IsAtom J)
    (hC : Supported D L C) (hL : IsAtom L) (M : ℕ)
    (hM : ∀ g, levelFour (D.rebase (mark b)).moving.variation b (g ^ M) = 1)
    (hN : ∀ g, levelFour (D.rebase (mark y)).moving.variation y (g ^ M) = 1)
    (ι : ℚ_[2] →+* ℂ) {T : M3 ℚ_[2]} (hT : T.map ι = R.l)
    (hR : Cross.Similarity B.Q C.Q R) {g : Loops b} {k : Loops y}
    (he : B.proj.Respects ((U).loopMatrices (classicalLine P) b (g ^ M)) →
      ∃ c : ℂ, C.proj.l ((U).loopMatrices (classicalLine P) y (k ^ M)) * R.l =
        c • (R.l * B.proj.l ((U).loopMatrices (classicalLine P) b (g ^ M)))) :
    T * ((hB.rebase (mark b)).powerSystem hJ M hM (eta _ g)).val.val =
      ((hC.rebase (mark y)).powerSystem hL M hN (eta _ k)).val.val * T := by
  let h₁ := hB.rebase (mark b)
  let h₂ := hC.rebase (mark y)
  have hx := h₁.preserves_levelFour (g^M) (by rw [map_pow]; exact hM _)
  have hy := h₂.preserves_levelFour (k^M) (by rw [map_pow]; exact hN _)
  rw [rebase_loops D ι] at hx hy
  obtain ⟨c, hc⟩ := he hx.1
  have hu := normalize_cross (h₁.nondegenerate hJ) hR hx.2.2 hy.2.2 hc
  apply Matrix.map_injective ι.injective
  simp only [Matrix.map_mul, hT, powerSystem, h₁.powered_eta hJ ι M hM g,
    h₂.powered_eta hL ι M hN k, rebase_loops D ι]
  exact hu.symm

end Supported

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! Exact intertwining of powered returns over a ramified source. -/

namespace ZilberPink.RiemannCover
open PathCover MvPolynomial PlaneBranch
noncomputable section
variable {P Q : Finset ℂ} {b : punctured P} {c : punctured Q}

theorem PowerLift.pow {d : ℕ} {q r : Poly} {a : ℂ} {g : Loops b} {w : Loops c}
    (h : PowerLift d q r a g w) (n : ℕ) : PowerLift d q r a (g ^ n) (w ^ n) := by
  obtain ⟨γ, δ, ξ, ν, rfl, rfl, h⟩ := h
  induction n with
  | zero =>
    have he := h 0
    simp only [Path.source] at he
    exact ⟨.refl _, .refl _, .refl _, .refl _, rfl, rfl, fun _ => he⟩
  | succ n ih =>
    obtain ⟨s, t, u, v, hs, ht, hk⟩ := ih
    rw [pow_succ, pow_succ, ←hs, ←ht]
    refine ⟨γ.trans s, δ.trans t, ξ.trans u, ν.trans v, rfl, rfl, fun i => ?_⟩
    rw [Path.trans_apply, Path.trans_apply, Path.trans_apply, Path.trans_apply]
    split
    · exact h _
    exact hk _

end
end ZilberPink.RiemannCover

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Filter PathCover RiemannCover AffineLine PlaneVariation HalfTurns Trace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {b y : punctured P}
    {q p : PlaneBranch.Poly} {a : ℂ} {f : ℂ → ℂ} {d : ℕ}

theorem Block.powerLift_return {W : Variation (model P) r} {L T : Block r}
    {v w : ℂ → Vec 3} {R : RationalChange 3}
    (hv : L.MovingGerm W (mark b) v b.val)
    (hw : T.MovingGerm W (mark y) w y.val)
    (hR : Cross.Similarity L.Q T.Q R) (hf : PlaneBranch.Branch q 0 a f)
    (ht : Tendsto (fun t => MvPolynomial.eval ![t, f t] p) (𝓝[≠] 0) (𝓝[≠] y.val))
    (hm : ∀ᶠ t in 𝓝 0, Cross.Match v w R.l (b.val + t ^ d) (MvPolynomial.eval ![t, f t] p))
    {g : Loops b} {k : Loops y} (hk : PowerLift d q p a g k)
    (hS : L.proj.Respects (W.loopMatrices (classicalLine P) b g)) :
    ∃ c : ℂ, T.proj.l (W.loopMatrices (classicalLine P) y k) * R.l =
      c • (R.l * L.proj.l (W.loopMatrices (classicalLine P) b g)) := by
  obtain ⟨γ, δ, ξ, ν, rfl, rfl, h⟩ := hk
  obtain ⟨n, K, hy⟩ := hw.2.2
  apply Block.parameter_return (γ := γ) (δ := δ) (ξ := ξ) (ν := ν)
    (d := fun t => b.val + t ^ d) hv (ht.eventually hy) hR hf hm
    (fun s => ⟨analyticAt_const.add (analyticAt_id.pow d), (h s).1.symm⟩) (fun s => (h s).2) _ hS
  filter_upwards [self_mem_nhdsWithin] with t hn
  exact fun he => pow_ne_zero d hn (add_eq_left.mp he)

namespace Supported
variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
  {J L : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s} {R : RationalChange 3}
  {v w : ℂ → Vec 3}
local notation "U" => D.moving.variation

/-- The normalized returns on both summands intertwine exactly. -/
theorem powerLift_power (hB : Supported D J B) (hJ : IsAtom J)
    (hC : Supported D L C) (hL : IsAtom L) (M : ℕ)
    (hM : ∀ g, levelFour (D.rebase (mark b)).moving.variation b (g ^ M) = 1)
    (hN : ∀ g, levelFour (D.rebase (mark y)).moving.variation y (g ^ M) = 1)
    (ι : ℚ_[2] →+* ℂ) {T : M3 ℚ_[2]} (hT : T.map ι = R.l)
    (hv : B.MovingGerm U (mark b) v b.val) (hw : C.MovingGerm U (mark y) w y.val)
    (hR : Cross.Similarity B.Q C.Q R) (hf : PlaneBranch.Branch q 0 a f)
    (ht : Tendsto (fun t => MvPolynomial.eval ![t, f t] p) (𝓝[≠] 0) (𝓝[≠] y.val))
    (hm : ∀ᶠ t in 𝓝 0, Cross.Match v w R.l (b.val + t ^ d) (MvPolynomial.eval ![t, f t] p))
    {g : Loops b} {k : Loops y} (hk : PowerLift d q p a g k) :
    T * ((hB.rebase (mark b)).powerSystem hJ M hM (eta _ g)).val.val =
      ((hC.rebase (mark y)).powerSystem hL M hN (eta _ k)).val.val * T :=
  hB.normalized_power_of_returns hJ hC hL M hM hN ι hT hR
    (Block.powerLift_return hv hw hR hf ht hm (hk.pow M))

end Supported

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Simultaneous ordinary and twisted returns for a pair of ternary blocks

Either highest line may be stationary at its mark. First take a
ramified local parameter in the source, then resolve the plane branch.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
open Matrix Coordinates Filter PathCover RiemannCover AffineLine HalfTurns Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {b y : punctured P} {z : Space P} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) z}
  {J L : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s} {R : RationalChange 3}
  {v w : ℂ → Vec 3}
local notation "W" => D.moving.variation

theorem matchedPowers_ramified (hB : Supported D J B) (hJ : IsAtom J)
    (hC : Supported D L C) (hL : IsAtom L) (M : ℕ)
    (hM : ∀ g, levelFour (D.rebase (mark b)).moving.variation b (g ^ M) = 1)
    (hN : ∀ g, levelFour (D.rebase (mark y)).moving.variation y (g ^ M) = 1)
    (ι : ℚ_[2] →+* ℂ) {T : M3 ℚ_[2]} (hT : T.map ι = R.l)
    (hv : B.MovingGerm W (mark b) v b.val) (hw : C.MovingGerm W (mark y) w y.val)
    {a : Fin 3 → ℤ} {H : Mat 3}
    (hpol : Polarized 0 a C.Q H) (hshape : Shape a) (hpiece : w y.val ∈ piece a H 1)
    (hR : Cross.Similarity B.Q C.Q R) (hm : Cross.Match v w R.l b.val y.val) :
    ∀ᶠ σ in fixing b, ∀ τ : baseAut y, σ.val = τ.val →
      MatchedPowers ((hB.rebase (mark b)).powerSystem hJ M hM) ((hC.rebase (mark y)).powerSystem hL M hN) T σ τ := by
  obtain ⟨d, hd, f, hf, hf₀, hft, hrel, q, hq, hdq⟩ :=
    cross_graph_ramified rfl rfl hv hw hpol hshape hpiece hR hm
  obtain ⟨p, s, u, hu, hdu, he⟩ := PlaneBranch.resolve_branch hf hq hdq
  have hr : y.val = MvPolynomial.eval ![0, u 0] s := hf₀.symm.trans he.self_of_nhds
  have hfu : Tendsto (fun t => MvPolynomial.eval ![t, u t] s) (𝓝[≠] 0) (𝓝[≠] y.val) :=
    hft.congr' (he.filter_mono nhdsWithin_le_nhds)
  have ht : ∀ᶠ t in 𝓝 0, Cross.Match v w R.l (b.val + t ^ d) (MvPolynomial.eval ![t, u t] s) := by
    filter_upwards [hrel, he] with t hm he
    rwa [←he]
  let hx := hB.rebase (mark b)
  let hy := hC.rebase (mark y)
  let E : Set (Completed b × Completed y) :=
    {z | T * (hx.powerSystem hJ M hM z.1).val.val = (hy.powerSystem hL M hN z.2).val.val * T}
  have h₁ := LocalAction.powered_continuous _ _ M hM (hx.continuous_representation hJ)
  have h₂ := LocalAction.powered_continuous _ _ M hN (hy.continuous_representation hL)
  have hc : IsClosed E :=
    isClosed_eq (continuous_const.mul ((Units.continuous_val.comp h₁.subtype_val).comp continuous_fst))
      (((Units.continuous_val.comp h₂.subtype_val).comp continuous_snd).mul continuous_const)
  obtain ⟨G, hG, hg⟩ := power_transport hd hu hdu hr hc fun _ _ h =>
    hB.powerLift_power hJ hC hL M hM hN ι hT hv hw hR hu hfu ht h
  exact hg.mono fun _ h τ he => ⟨G, hG, h τ he⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
