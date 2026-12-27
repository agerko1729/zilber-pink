import ZilberPink.Isolation.ExcludedPairs

/-!
# Horizontal dimensions and motion of a projection

Let V and W have the same weight on a smooth model B, and let Z
be special for their direct sum J. Write a for orbit dimension,
h for generic horizontal dimension and p for period dimension.
If p_V(Z) = 0, we prove

    codim_B(Z) + p_J(Z) ≤ h_W + a_V(B) - a_V(Z).

The proof compares two bounds at the same point of Z. The loss
of horizontal dimension bounds codimension. The horizontal
dimension in the kernel of projection to V bounds period dimension.

On an external product, local lower bounds for the codimensions
of the two period fibers give a lower bound for the left hand
side. This yields separate criteria for motion of each projection.
No monodromy or arithmetic assumptions enter these criteria.
-/

/-! ## Period tangents in the horizontal kernel -/

namespace ZilberPink.Coordinates.HorizontalFrame

open Set Filter OrbitLoss
open scoped Topology Matrix.Norms.Elementwise

variable {d r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {H F : Vec d → Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {G : Set (Mat r)} {φ : Mat r → Mat s}

/-- A constant image of the Weil operator forces the real-arc tangent
to lie in the representation kernel. Modulo the parabolic this tangent
represents twice the horizontal flag velocity. -/
theorem flagRank_le_horizontal_kernel (hF : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t))
    (hG : RationalGroup G) (ht : ∀ᶠ t in 𝓝 (0 : Vec d), hodgeTorus w a (H t) ⊆ G)
    (hr : RegularHom G φ) (hc : ∀ᶠ t in 𝓝 (0 : Vec d),
      φ (torusOperator w a (H t) Complex.I) = φ (torusOperator w a (H 0) Complex.I)) :
    (flagRank a F : ℤ) ≤ horizontalRank a (H 0) (lieSpace hG ⊓ (fderiv ℂ φ 1).toLinearMap.ker) := by
  have hb := hp.self_of_nhds.basis
  obtain ⟨E, h₀, he, hker⟩ := hF.normalized hb
  have hd := he.flags.self_of_nhds.1
  let U := (lieSpace hG ⊓ (fderiv ℂ φ 1).toLinearMap.ker) ⊓ horizontalSpace a (E 0)
  have hm : (flagDerivative a E).range ≤ U.map (lowerCoordinates a (E 0)) := by
    rintro _ ⟨v, rfl⟩
    let f := horizontalArc w a H v
    let X : Mat r := fun i j => deriv (fun t : ℝ => f t i j) 0
    have hf := he.horizontalArc_analyticAt hp v
    have h0 : f 0 = 1 := horizontalArc_zero w a H v hb
    have hv : Tendsto (fun t : ℝ => (t : ℂ) • v) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.smul continuous_const :
        Continuous (fun t : ℝ => (t : ℂ) • v)).tendsto 0
    have hj := ht.self_of_nhds (torusOperator_mem w a _ hb (inv_ne_zero Complex.I_ne_zero))
    have hk := ht.self_of_nhds (torusOperator_mem w a _ hb Complex.I_ne_zero)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ G ∧ φ (f t) = 1 := by
      filter_upwards [hv.eventually (ht.and (hp.and hc))] with t h
      have hi := h.1 (torusOperator_mem w a _ h.2.1.basis Complex.I_ne_zero)
      refine ⟨hG.mul_mem _ hi _ hj, ?_⟩
      have he0 : torusOperator w a (H 0) Complex.I * torusOperator w a (H 0) Complex.I⁻¹ = 1 := by
        simpa only [f, horizontalArc, Complex.ofReal_zero, zero_smul] using h0
      unfold f horizontalArc
      rw [hr.mul _ hi _ hj, h.2.2, ← hr.mul _ hk _ hj, he0, hr.one]
    have hl : X ∈ lie G := hG.real_deriv_mem_lie h0 (hnear.mono fun _ h => h.1) hf
    have hy : HasDerivAt f X 0 := by
      change HasDerivAt (fun t i j => f t i j) (fun i j => X i j) 0
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hf i j).differentiableAt.hasDerivAt
    have hh := ((hr.analyticAt (A := 1) (by simp)).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have hf' : HasDerivAt (φ ∘ f) (fderiv ℂ φ 1 X) 0 := hh.comp_hasDerivAt_of_eq 0 hy h0.symm
    have hc' : φ ∘ f =ᶠ[𝓝 0] fun _ => 1 := hnear.mono fun _ h => h.2
    have hz : fderiv ℂ φ 1 X = 0 := by rw [← hf'.deriv, hc'.deriv_eq, deriv_const]
    have hP := (lowerCoordinates_eq_zero_iff a (E 0) _ (isUnit_iff_ne_zero.mpr hd)).mpr
      (he.horizontalArc_mod_parabolic hp h₀ v)
    rw [map_sub, map_smul, lowerCoordinates_tangent hd, sub_eq_zero] at hP
    have hX : X ∈ horizontalSpace a (E 0) := by
      have hT : tangent E v * (E 0)⁻¹ ∈ horizontalSpace a (E 0) := by
        intro i j hij
        rw [mul_assoc, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), mul_one]
        exact (mem_step_iff a (E 0) (isUnit_iff_ne_zero.mpr hd) _ _).mp (he.horizontal v j) i (by omega)
      have hsub := parabolic_le_horizontal a hd (he.horizontalArc_mod_parabolic hp h₀ v)
      exact sub_add_cancel X _ ▸ (horizontalSpace a (E 0)).add_mem hsub ((horizontalSpace a (E 0)).smul_mem _ hT)
    refine ⟨(2 : ℂ)⁻¹ • X, U.smul_mem _ ⟨⟨hl, hz⟩, hX⟩, ?_⟩
    change lowerCoordinates a (E 0) X = (2 : ℂ) • flagDerivative a E v at hP
    rw [map_smul, hP, inv_smul_smul₀ two_ne_zero]
  rw [← flagRank_eq_of_flagKernel_eq hd hF.flags.self_of_nhds.1 hker, ← h₀, horizontalRank, rank_eq_finrank_lowerCoordinates a hd]
  exact Int.ofNat_le.mpr (Submodule.finrank_mono hm)

end ZilberPink.Coordinates.HorizontalFrame

namespace ZilberPink.Coordinates.Variation
open Set Filter OrbitLoss
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r s : ℕ} {V : Variation B.M r} {C : Variation B.M s}

theorem JointRanksAt.period_le_horizontal_kernel {Z : Subvariety B.X} {x : B.X}
    (hx : V.JointRanksAt Z x) (hp : C.data.p Z = 0)
    {φ : Mat r → Mat s} (hn : B.M.Near x (V.ChartRepresentation C x x φ)) :
    V.data.p Z ≤ horizontalRank V.label (V.H x x) (V.pointLieSpace x ⊓ (fderiv ℂ φ 1).toLinearMap.ker) := by
  obtain ⟨hg, _, ⟨A⟩, hmax⟩ := hx
  have hi := hn.self.1
  have hj := hn.self.2.1
  have hq := A.plot.eventually_of_near (show B.M.Near (A.g 0) (V.ChartRepresentation C x x φ) by rwa [A.center])
  have hu := A.plot.eventually_of_near (A.center.symm ▸ (V.groupGerm_of_max A.toLocalPlot hi hg))
  obtain ⟨F, hF⟩ := V.transversality x _ A.g A.plot (hq.mono fun _ h' => h'.1)
  let H := V.H x ∘ A.g
  have hb : ∀ᶠ t in 𝓝 0, Polarized V.weight V.label (V.Q x) (H t) :=
    hq.mono fun _ h' => V.polarized _ _ h'.1
  have ht : ∀ᶠ t in 𝓝 0, hodgeTorus V.weight V.label (H t) ⊆ V.markedGroup x x := by
    filter_upwards [A.lands, hu] with t hv h'
    have hsub := (h' hv).2
    rw [A.center] at hsub
    exact (torus_le_pointGroup _ _ _).trans hsub
  have hf := C.eventually_step_eq_of_period_zero hp A.plot A.lands (show A.g 0 ∈ C.patch x by rwa [A.center])
  have hc : ∀ᶠ t in 𝓝 0, φ (torusOperator V.weight V.label (H t) Complex.I) =
      φ (torusOperator V.weight V.label (H 0) Complex.I) := by
    filter_upwards [hq, hf] with t hr he
    have hy := C.polarized _ _ hr.2.1
    have hx' := C.polarized _ _ hj
    rw [A.center] at he
    simp only [H, Function.comp_apply, A.center, hr.2.2.2 _ Complex.I_ne_zero, hn.self.2.2.2 _ Complex.I_ne_zero]
    exact torusOperator_eq_of_pieces_eq _ _ _ _ _ hy.basis hx'.basis (hy.piece_eq_of_step_eq hx' he) Complex.I
  have hk := hF.flagRank_le_horizontal_kernel hb (V.markedGroup_rational hi) ht hn.self.2.2.1 hc
  rw [hmax _ A.toLocalPlot x hi F hF, Function.comp_apply, A.center] at hk
  exact hk

end
end ZilberPink.Coordinates.Variation

/-! ## Cancellation of the joint horizontal dimension -/

namespace ZilberPink.Coordinates.OrbitLoss
open Set Matrix GradeProjection HodgeSum JointCentralizer
open private kill kill_cons indices kill_filtration from ZilberPink.OrbitLoss.Filtration
open private generic_eq horizontal_bounds horizontal_image from ZilberPink.MovingPeriods.Horizontal
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s) (hw : V.weight = W.weight) (x : B.X)
local notation "U" => V.directSum W hw
local notation "L" => MTQuotient.l (projLeft r s)
local notation "R" => MTQuotient.l (projRight r s)
local notation "F₁" => V.H x x
local notation "F₂" => W.H x x
local notation "F₃" => Variation.H (U) x x

private theorem generic_horizontal_le (y : B.X) :
    horizontalRank V.label (V.H y y) (lieSpace (V.rational_genericGroup B.smooth y)) ≤
      horizontalRank V.label F₁ (lieSpace (V.rational_genericGroup B.smooth x)) := by
  obtain ⟨P, hi, hm, he⟩ := exists_transport_grading V x y
  let D := fun t => bracket (grade V.weight V.label (V.H t t))
  change ∀ T, P (D y T) = D x (P T) at he
  have eq (ns : List ℤ) (T : Mat r) : P (kill (D y) ns T) = kill (D x) ns (P T) := by
    induction ns with
    | nil => rfl
    | cons n ns ih => rw [kill_cons, kill_cons, map_sub, map_smul, he, ih]
  have hb (t) := (V.polarized t t (V.covers t)).basis
  have hp (T : Mat r) (l : ℤ) : P T ∈ filtrationSpace V.label (V.H x x) l ↔
      T ∈ filtrationSpace V.label (V.H y y) l := by
    rw [← kill_filtration V.weight (hb x), ← kill_filtration V.weight (hb y), ← eq, ← map_zero P, hi.eq_iff, map_zero P]
  let S := lieSpace (V.rational_genericGroup B.smooth y) ⊓ horizontalSpace V.label (V.H y y)
  unfold horizontalRank
  rw [← filtrationSpace_zero V.label (hb y), ← filtrationSpace_zero V.label (hb x)]
  have ha := Filtered.rank_map_of_iff P _ _ S (fun T _ => hp T 0)
  refine ha.ge.trans (Filtered.rank_mono _ ?_)
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨hm hT.1, (hp T 1).mpr hT.2⟩

/-- The ambient horizontal dimension can be computed even in the
marking of a point with smaller Mumford–Tate group. -/
theorem horizontal_genericGroup :
    horizontalRank V.label F₁ (lieSpace (V.rational_genericGroup B.smooth x)) =
      genericHorizontalRank (B := B) V := by
  obtain ⟨y, _, hy⟩ := (V.domain_isGreatest (whole B.X)).1
  rw [← horizontal_eq_generic V hy, pointHorizontalRank, ← generic_eq V y hy]
  exact le_antisymm (generic_horizontal_le V y x) (generic_horizontal_le V x y)

private theorem generic_horizontal_sum :
    horizontalRank (U).label F₃ (lieSpace ((U).rational_genericGroup B.smooth x)) ≤
      genericHorizontalRank (B := B) V + genericHorizontalRank (B := B) W := by
  let g := (U).rational_genericGroup B.smooth x
  let G := lieSpace g
  have h : (U).pointLieSpace x ≤ G := lieSpace_mono ((U).markedGroup_rational ((U).covers x)) g
    (pointGroup_le _ _ _ g ((U).torus_subset_genericGroup x))
  have ha := (U).grade_mem_markedLie ((U).covers x)
  have ht := (horizontal_bounds V W hw x (G := G) (generic_blocks V W hw x)
    (fun _ hy => g.commutator_mem_lie (h ha) hy)).2.2
  obtain ⟨he, he'⟩ := V.generic_projections W x hw
  change G.map L = _ at he
  change G.map R = _ at he'
  rw [he, he', horizontal_genericGroup V, horizontal_genericGroup W] at ht
  exact ht

/-- Strict projection persists on the first horizontal step. -/
private theorem horizontal_left_kernel :
    horizontalRank (U).label F₃ ((U).pointLieSpace x ⊓ (L).ker) =
      pointHorizontalRank (B := B) (U) x - pointHorizontalRank (B := B) V x := by
  let G := (U).pointLieSpace x
  have hG : Blocks G := fun _ ht => V.directSum_lie_block W hw x ht
  have hg : ∀ X ∈ G, bracket (grade (U).weight (U).label F₃) X ∈ G :=
    fun _ ht => ((U).markedGroup_rational ((U).covers x)).commutator_mem_lie
      ((U).grade_mem_markedLie ((U).covers x)) ht
  have h₁ := (V.polarized x x (V.covers x)).basis
  have h₂ := (W.polarized x x (W.covers x)).basis
  have h₃ := ((U).polarized x x ((U).covers x)).basis
  let D := G ⊓ horizontalSpace (U).label F₃
  have he (X) (hx : X ∈ G) : (F₃)⁻¹ * X * F₃ =
      block ((F₁)⁻¹ * L X * F₁) ((F₂)⁻¹ * R X * F₂) := by
    conv_lhs => rw [hG X hx, show F₃ = block F₁ F₂ from rfl, block_inv h₁ h₂, block_mul, block_mul]
  have hl : D.map L = G.map L ⊓ horizontalSpace V.label F₁ :=
    horizontal_image h₃ hg V.label F₁ h₁ L (Fin.castAdd s) (Fin.append_left _ _) (by
      intro X hx i j
      rw [he X hx, block_ll])
  let Q : WeightedVariation B.M V.weight := ⟨s, W, hw.symm⟩
  obtain ⟨_, _, hu, hs⟩ := (PairGain.left_chart V.asWeighted Q x).projection rfl
  change G.map L = V.pointLieSpace x at hu
  let P := parabolicSpace (U).label F₃
  let T := parabolicSpace V.label F₁
  change Filtered.Strict L P T G at hs
  have hd : Filtered.Strict L P T D := by
    unfold Filtered.Strict at hs ⊢
    rw [hl, inf_assoc (G.map L), inf_eq_right.mpr (parabolic_le_horizontal _ h₁)]
    unfold D
    rw [inf_assoc, inf_eq_right.mpr (parabolic_le_horizontal _ h₃)]
    exact hs
  have hk := hd.rank_sub_image
  rw [hl, hu] at hk
  unfold horizontalRank
  rw [inf_right_comm]
  exact hk.symm

theorem period_add_horizontal_of_left_zero {Z : Subvariety B.X} (hj : (U).JointRanksAt Z x)
    (hp : V.data.p Z = 0) :
    (U).data.p Z + pointHorizontalRank (B := B) V x ≤ pointHorizontalRank (B := B) (U) x := by
  have hn : B.M.Near x ((U).ChartRepresentation V x x (L)) := by
    refine ((U).openPatch x x ((U).covers x)).mono fun y hy => ?_
    have hh : (U).ChartQuotient V x x (projLeft r s) y := ⟨hy, hy.1, V.directSum_compatible_left W hw hy⟩
    exact hh.representation rfl
  have hk := hj.period_le_horizontal_kernel (B := B) hp hn
  have he : (fderiv ℂ (L) 1).toLinearMap = L :=
    congrArg ContinuousLinearMap.toLinearMap (LinearMap.toContinuousLinearMap (L)).hasFDerivAt.fderiv
  rw [he, horizontal_left_kernel] at hk
  exact le_sub_iff_add_le.mp hk

theorem horizontal_drop_le (T : Variation B.M r) (y : B.X) :
    genericHorizontalRank (B := B) T - pointHorizontalRank (B := B) T y ≤
      T.data.a (whole B.X) - T.pointOrbitRank y := by
  let G := T.rational_genericGroup B.smooth y
  let H := T.pointLieSpace y
  have hi : H ≤ lieSpace G := lieSpace_mono (T.markedGroup_rational (T.covers y)) G
    (pointGroup_le _ _ _ G (T.torus_subset_genericGroup y))
  have hd := horizontalRank_sub hi T.label (T.polarized _ _ (T.covers y)).basis
  rw [horizontal_genericGroup T y, ← T.domain_eq_generic_rank y] at hd
  have hn := Filtered.rank_nonneg (H ⊔ horizontalSpace T.label (T.H y y)) (lieSpace G)
  change genericHorizontalRank (B := B) T - pointHorizontalRank (B := B) T y =
    T.data.a (whole B.X) - T.pointOrbitRank y - _ at hd
  omega

theorem special_bound_of_left_zero {Z : Subvariety B.X} (hz : Z ∈ (U).data.special)
    (hp : V.data.p Z = 0) :
    sdim (whole B.X) - sdim Z + (U).data.p Z ≤
      genericHorizontalRank (B := B) W + (V.data.a (whole B.X) - V.data.a Z) := by
  obtain ⟨y, hy, hj, hd⟩ := codimension_of_special (B := B) (U) hz
  have hy' := (V.directSum_quotient_left W hw).representation.max_of_max B.smooth hy hj.2.1
  have ht := period_add_horizontal_of_left_zero V W hw y hj hp
  have hb := horizontal_drop_le (B := B) V y
  rw [hy'] at hb
  have hg := generic_horizontal_sum V W hw y
  unfold pointHorizontalRank at ht hb
  omega

end
end ZilberPink.Coordinates.OrbitLoss

/-! ## Lower bounds on the product -/

namespace ZilberPink.Coordinates.WeightedVariation
open Set OrbitLoss
open private codim_if_contracted from ZilberPink.MovingPeriods.HorizontalMatches
noncomputable section

variable {A B : ModelObj} {w : ℤ} (U : WeightedVariation A.M w) (V : WeightedVariation B.M w)
    {x : A.X} {y : B.X}
local notation "C" => A.product B
local notation "F" => A.M.regular_fst B.M
local notation "G" => A.M.regular_snd B.M
local notation "L" => pullback F U
local notation "R" => pullback G V
local notation "J" => WeightedVariation.V (U.externalPair (A := A) (B := B) V)
local notation "k" => U.V.data.a (whole A.X)
local notation "l" => V.V.data.a (whole B.X)
local notation "u" => genericHorizontalRank (B := A) U.V
local notation "v" => genericHorizontalRank (B := B) V.V

private theorem horizontal_surjective {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hs : Function.Surjective f) :
    genericHorizontalRank (B := A) (V.V.pullback hf) = v := by
  obtain ⟨t, _, ht⟩ := (V.V.domain_isGreatest (whole B.X)).1
  obtain ⟨s, rfl⟩ := hs t
  let T := V.V.pullback hf
  have hr : T.pointOrbitRank s = T.data.a (whole A.X) := le_antisymm
    ((T.domain_isGreatest _).2 ⟨s, mem_univ _, rfl⟩)
    (((V.V.pullback_ranks hf B.smooth _).2.le.trans (V.V.domain_mono (le_whole _))).trans_eq ht.symm)
  exact (horizontal_eq_generic T hr).symm.trans (horizontal_eq_generic V.V ht)

variable {Z : Subvariety (A.product B).X} {p q : ℤ}

/-- Through the marked pair take a contracted member of Z of at least
the generic fiber dimension. Its projections are both contracted. -/
theorem external_codim_period
    (hz : (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X))
    (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q) :
    p + q ≤ sdim (whole (C).X) - sdim Z + (J).data.p Z := by
  obtain ⟨T, _, ht, hr, hd⟩ := (J).exists_large_contracted (B := C) hz
  have h₁ := (MovingField.left (B := C) (L) (R)).period_le (C).smooth T
  have h₂ := (MovingField.right (B := C) (L) (R)).period_le (C).smooth T
  have hg := codim_if_contracted U V ht hp hq
    (le_antisymm (h₁.trans_eq hr) (Int.natCast_nonneg _))
    (le_antisymm (h₂.trans_eq hr) (Int.natCast_nonneg _))
  omega

theorem positive_left_of_horizontal
    (hZ : Z ∈ (J).data.special) (hz : (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X))
    (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : v + (k - U.V.pointOrbitRank x) < p + q) :
    0 < (U.V.pullback F).data.p Z := by
  refine lt_of_le_of_ne (Int.natCast_nonneg _) fun hn => ?_
  have ht := special_bound_of_left_zero (B := C) (L).V (R).V ((L).weight.trans (R).weight.symm) hZ hn.symm
  have hg : genericHorizontalRank (B := C) (R).V = v :=
    horizontal_surjective (A := C) (B := B) V G (fun t => ⟨⟨x, t⟩, rfl⟩)
  have hi : (L).V.data.a (whole (C).X) ≤ k :=
    (U.V.pullback_ranks F A.smooth _).2.le.trans (U.V.domain_mono (le_whole _))
  have hj : U.V.pointOrbitRank x ≤ (L).V.data.a Z :=
    ((L).V.domain_isGreatest Z).2 ⟨⟨x, y⟩, hz, rfl⟩
  exact ((U.external_codim_period V hz hp hq).trans (ht.trans (add_le_add hg.le
    (sub_le_sub hi hj)))).not_gt hh

theorem positive_right_of_horizontal
    (hZ : Z ∈ (J).data.special) (hz : (⟨x, y⟩ : (C).X) ∈ (Z : Set (C).X))
    (hp : U.V.PeriodCodimAt (B := A) x p) (hq : V.V.PeriodCodimAt (B := B) y q)
    (hh : u + (l - V.V.pointOrbitRank y) < p + q) :
    0 < (V.V.pullback G).data.p Z := by
  refine lt_of_le_of_ne (Int.natCast_nonneg _) fun hn => ?_
  let T := (R).plus (L)
  have he (W : Subvariety (C).X) : (J).data.a W = T.V.data.a W :=
    (R).V.directSum_rank_comm (B := C) (L).V ((L).weight.trans (R).weight.symm) W
  have hr : (J).LocalHodgeRepresentation T.V :=
    representation_pair (W := (L))
      (MovingField.right (B := C) (L) (R)) (MovingField.left (B := C) (L) (R))
  have hz' : Z ∈ T.V.data.special :=
    ((J).special_eq_of_orbit_shift (C).smooth (c := 0) (fun W => (he W).trans (add_zero _).symm)) ▸ hZ
  have ht := special_bound_of_left_zero (B := C) (R).V (L).V ((R).weight.trans (L).weight.symm) hz' hn.symm
  have hg : genericHorizontalRank (B := C) (L).V = u :=
    horizontal_surjective (A := C) (B := A) U F (fun t => ⟨⟨t, y⟩, rfl⟩)
  have hi : (R).V.data.a (whole (C).X) ≤ l :=
    (V.V.pullback_ranks G B.smooth _).2.le.trans (V.V.domain_mono (le_whole _))
  have hj : V.V.pointOrbitRank y ≤ (R).V.data.a Z :=
    ((R).V.domain_isGreatest Z).2 ⟨⟨x, y⟩, hz, rfl⟩
  have hc := U.external_codim_period V hz hp hq
  rw [(hr.equal_on (A := C) (he Z).le).2] at hc
  exact (hc.trans (ht.trans (add_le_add hg.le (sub_le_sub hi hj)))).not_gt hh

end
end ZilberPink.Coordinates.WeightedVariation
