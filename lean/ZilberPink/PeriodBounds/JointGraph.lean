import ZilberPink.JointDominanceLoops
import ZilberPink.PeriodBounds.Exclusion

/-!
# Joint algebraic locus of a base point, a projector and a flag

Retaining the projector coordinates costs no additional dimension
in the incidence bound. The flag still needs a normalized chart.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open Set Matrix EndHodge GradeProjection IncidenceCount
open private slot realizes_matrix from ZilberPink.PeriodBounds.Witnesses
noncomputable section

abbrev parameters (r : ℕ) := AffinePrincipal.obj (PeriodAffine.unit ((r*r)*(r*r))) one_ne_zero
abbrev base (B : ModelObj) (r : ℕ) := B.product (parameters r)
abbrev space (B : ModelObj) (r : ℕ) := SolutionGraph.space (base B r) r

variable {B : ModelObj} {r : ℕ} {w : ℤ} {a : Fin r → ℤ}

def project (y : (space B r).X) : B.X := y.fst.fst

abbrev matrix (y : (space B r).X) : Mat r := SolutionGraph.matrix y

def projector (y : (space B r).X) : Mat (r*r) :=
  unpack (AffinePrincipal.vec _ y.fst.snd)

theorem regular (B : ModelObj) (r : ℕ) : (space B r).M.RegularInCharts B.M project :=
  (B.M.regular_fst (parameters r).M).comp (SolutionGraph.regular (base B r) r)

theorem regular_matrix (B : ModelObj) (r : ℕ) : RegularMatrix (space B r) matrix :=
  SolutionGraph.regular_matrix (base B r) r

theorem regular_projector (B : ModelObj) (r : ℕ) : RegularMatrix (space B r) projector :=
  fun i j => (AffinePrincipal.sliceCoord_regular _ one_ne_zero (Segre.index i j)).comp
    ((B.M.regular_snd (parameters r).M).comp (SolutionGraph.regular (base B r) r))

private def coordinates (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (y : (space B r).X) :=
  Fin.append (pack (projector y)) (SolutionGraph.coordinates w a C y)

private theorem coordinates_regular (B : ModelObj) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (i) :
    Scalar (space B r) (fun y => coordinates w a C y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [coordinates, Fin.append_left]
    exact regular_projector B r _ _
  · simp only [coordinates, Fin.append_right]
    exact SolutionGraph.coordinates_regular (base B r) w a C j

private theorem normalized_injOn (B : ModelObj) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (hc : C.det ≠ 0) :
    InjOn (fun y : (space B r).X => (project y, coordinates w a C y))
      {y | SolutionGraph.Normalized a C (matrix y)} := by
  intro x hx y hy he
  have h : coordinates w a C x = coordinates w a C y := congrArg Prod.snd he
  apply SolutionGraph.normalized_injOn (base B r) w a C hc hx hy
  refine Prod.ext (ProjectiveModel.Product.ext (congrArg Prod.fst he) ?_) ?_
  · apply AffinePrincipal.vec_injective
    funext i
    simpa only [coordinates, Fin.append_left, projector, pack_unpack] using congrFun h (Fin.castAdd (r*r) i)
  · funext i
    simpa only [coordinates, Fin.append_right] using congrFun h (Fin.natAdd ((r*r)*(r*r)) i)

/-- The projector parameters have dimension at most d, and the flag rank
relative to the moving space is at most p. Together they add at most d+p
to the algebraic dimension of the projected locus. -/
theorem flag_dimension_le {C : Mat r} (hc : C.det ≠ 0) {Z : Subvariety (space B r).X}
    (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized a C (matrix y))
    {I : Type} (k : I → (space B r).X) (hk : closure (range k) = (Z : Set (space B r).X))
    {N : Submodule ℂ (Mat r)} (H : I → Mat r) {b d p : ℕ}
    (hP : ∀ J, d < J.card → Dependent (fun i => pack (projector (k i))) b J)
    (hh : ∀ i, (H i).det ≠ 0) (he : ∀ i j, step a (matrix (k i)) j = step a (H i) j)
    (hi : ∀ i, projector (k i) * projector (k i) = projector (k i))
    (hg : ∀ i, grade w a (H i) ∈ fixedSpace (projector (k i)))
    (hd : ∀ i, grade w a (H i) - grade w a C ∈ N)
    (hr : ∀ i, Filtered.rank (parabolicSpace a (H i)) (fixedSpace (projector (k i)) ⊓ N) ≤ (p : ℤ)) :
    sdim Z ≤ sdim ((regular B r).imageClosure Z) + (d + p : ℕ) := by
  let L := (unpackEquiv r).symm.toLinearMap
  let F := FlagGerm.family N w a C L slot p hc
  have hF (i : I) : coordinates w a C (k i) ∈ F.locus := by
    apply (FlagGerm.mem_family N w a C L slot p hc _ _).mpr
    exact realizes_matrix hc (hh i) (hn _ (hk.subset (subset_closure (mem_range_self i))))
      (he i) (hi i) (hg i) (hd i) (hr i)
  obtain ⟨n, h⟩ := F.joint_degree b
  apply sdim_le_add_of_dependent (b := n) (regular B r) (coordinates_regular B w a C)
    ((normalized_injOn B w a C hc).mono hn) hk
  intro J hJ
  obtain ⟨q,hq,hdeg,hv,hz⟩ := h I _ (fun i => SolutionGraph.coordinates w a C (k i)) d hF hP J hJ
  refine ⟨q,hq,hdeg,hv,?_⟩
  rintro ⟨_,i,rfl⟩
  exact hz i

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-! ## A dense lift of a sample of points and projectors -/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ}

private def pair (y : (base B r).X) : B.M.Points × Mat (r*r) :=
  (B.M.point y.fst, unpack (AffinePrincipal.vec _ y.snd))

private def encode (z : B.M.Points × Mat (r*r)) : (base B r).X :=
  ⟨B.M.value z.1, PeriodAffine.into (pack z.2)⟩

private theorem pair_encode (z : B.M.Points × Mat (r*r)) : pair (encode z) = z := by
  apply Prod.ext
  · rfl
  change unpack (PeriodAffine.coords ((PeriodAffine.model _).point (PeriodAffine.into (pack z.2)))) = z.2
  rw [PeriodAffine.coords_into, unpack_pack]

private theorem continuous_encode : Continuous ((base B r).M.point ∘ encode) :=
  (B.M.segrePoints (parameters r).M).continuous.comp (continuous_fst.prodMk
    (PeriodAffine.coords.symm.continuous.comp
      ((unpackEquiv (r*r)).symm.toLinearMap.toContinuousLinearMap.continuous.comp continuous_snd)))

/-- Lift the entire ultrafilter and normalize the flag. Every remaining
sample in the lifted filter is Zariski dense in the same graph locus. -/
theorem lift_sample (V : Variation B.M r) {x : B.X} {P₀ : Mat (r*r)}
    {H : Ultrafilter (B.M.Points × Mat (r*r))} (hH : (H : Filter _) ≤ 𝓝 (B.M.point x, P₀)) :
    ∃ (e : ℕ) (k : Vec e → (space B r).X) (G : Ultrafilter (Vec e)) (Z : Subvariety (space B r).X),
      (G : Filter _) ≤ 𝓝 (0 : Vec e) ∧
      map (fun t => (B.M.point (project (k t)), projector (k t))) (G : Filter _) = H ∧
      project (k 0) = x ∧ projector (k 0) = P₀ ∧ (space B r).M.Plot k ∧ Locus k Z ∧
      (∀ S ∈ (G : Filter _), (Z : Set (space B r).X) ⊆ closure (k '' S)) ∧
      FlagLift (V.pullback (regular B r)) matrix k ∧
      ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized V.label (V.H x x) (matrix y) := by
  let A := base B r
  let w := (B.M.point x, P₀)
  obtain ⟨Q⟩ := A.smooth.2.exists_local_plot (encode w)
  have h : (H : Filter _) ≤ map (pair ∘ Q.g) (𝓝 0) := by
    intro T hT
    have ht : A.M.Near (encode w) (fun y => pair y ∈ T) := Q.near_of_eventually hT
    have ht' := (A.M.eventually_point_iff (encode w) (fun t => pair (A.M.value t) ∈ T)).mpr ht
    filter_upwards [((continuous_encode.tendsto w).mono_left hH).eventually ht'] with z hz
    change pair (encode z) ∈ T at hz
    rwa [pair_encode] at hz
  obtain ⟨F, hF, heq⟩ := ComplexGerms.Resolution.lift_ultra h
  let V' := V.pullback (B.M.regular_fst (parameters r).M)
  obtain ⟨a, ha, he, hf, _, hn⟩ := SolutionGraph.flag_of_plot (B := A) V' Q.plot
  obtain ⟨e, s, G, Z, hs, h₀, hG, hmap, hk, hz, hd⟩ := dense_sample (B := space B r) ha hF
  let k := a ∘ s
  have hit (t) : (B.M.point (project (k t)), projector (k t)) = (pair ∘ Q.g) (s t) :=
    congrArg pair (congrFun he (s t))
  have hc : (B.M.point (project (k 0)), projector (k 0)) = w := by
    rw [hit, h₀, Function.comp_apply, Q.center, pair_encode]
  have ht : Tendsto s (𝓝 0) (𝓝 0) := h₀ ▸ hs.continuousAt.tendsto
  refine ⟨e, k, G, Z, hG, ?_, congrArg (B.M.value ∘ Prod.fst) hc, congrArg Prod.snd hc, hk, hz, hd, ?_, ?_⟩
  · rw [show (fun t => (B.M.point (project (k t)), projector (k t))) = (pair ∘ Q.g) ∘ s from funext hit,
      ← Filter.map_map, hmap, heq]
  · unfold FlagLift
    simp only [k, Function.comp_apply, h₀]
    exact ht.eventually hf
  rw [Q.center] at hn
  exact hz.minimal _ (SolutionGraph.normalized_closed A _ _) (ht.eventually hn)

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

/-!
## Joint dimension drop for a fixed family of witnesses

Track the point and the witness simultaneously. If the projection
to the base moves, the differential rank on the resolved sample is
strictly less than the algebraic dimension allowed for the projectors.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open Set Filter EndHodge GradeProjection
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r d q : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {k : Vec d → (space B r).X} {l : Filter (Vec d)} [l.NeBot]
  {Z : Subvariety (space B r).X}

theorem dimension_drop (hk : (space B r).M.Plot k) (hz : Locus (B := space B r) k Z)
    (hl : l ≤ 𝓝 0) (hd : ∀ S ∈ l, (Z : Set (space B r).X) ⊆ closure (k '' S))
    (hf : FlagLift (V.pullback (regular B r)) matrix k)
    (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized V.label
      (V.H (project (k 0)) (project (k 0))) (matrix y))
    (ho : ∀ᶠ t in l, point (project (k t)) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V (project (k 0)) {projector (k t)} (project (k t)))
    (hdep : DimAtMost l (fun t => pack (projector (k t))) q)
    (hne : ¬ ∀ᶠ t in 𝓝 0, project (k t) = project (k 0))
    (Q : SmoothPiece B ((regular B r).imageClosure Z)) (y : Q.B.X) :
    sdim Z < (q : ℤ) + (V.pullback Q.regular).monodromyOrbitRank y := by
  let f := regular B r
  let W := f.imageClosure Z
  let g := project ∘ k
  let x := g 0
  have hw : Locus g W := hz.image f
  have hlt (t : Vec d) (ht : g t ∈ (W : Set B.X)) : point (g t) < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr ht) fun he => ?_
    have hh : ∀ᶠ u in 𝓝 0, g u = g t := hw.lands.mono fun _ h => he.ge h
    exact hne (hh.mono fun _ h => h.trans hh.self_of_nhds.symm)
  have hsub : W ≤ Y := by
    have hY : {t | g t ∈ (Y : Set B.X)} ∈ l := ho.mono fun _ h => h.1.1 rfl
    have h : (Z : Set (space B r).X) ⊆ project ⁻¹' (Y : Set B.X) :=
      (hd _ hY).trans (closure_minimal (image_subset_iff.mpr Subset.rfl) (Y.isClosed.preimage f.continuous))
    exact closure_minimal (image_subset_iff.mpr h) Y.isClosed
  obtain ⟨N, hN⟩ := plot_moving_loss V (f.preservesPlots hk) hw Q y
  let p := (V.pullback Q.regular).monodromyOrbitRank y - sdim W - 1
  let H := fun t => V.H x (g t)
  let P := fun t => projector (k t)
  obtain ⟨U, hU, b, hb⟩ := hdep
  let T := {t | t ∈ U ∧ k t ∈ (Z : Set (space B r).X) ∧ (H t).det ≠ 0 ∧
      (∀ j, step V.label (matrix (k t)) j = step V.label (H t) j) ∧
      P t * P t = P t ∧ grade V.weight V.label (H t) ∈ fixedSpace (P t) ∧
      grade V.weight V.label (H t) - grade V.weight V.label (V.H x x) ∈ N ∧
      Filtered.rank (parabolicSpace V.label (H t)) (fixedSpace (P t) ⊓ N) ≤ p}
  have hT : T ∈ l := by
    filter_upwards [hU, hl hz.lands, hl hw.lands, ho, hl hN, hl hf] with t ht hz hw ho hn hf
    obtain ⟨hy, P', hP', hi, ha, hr⟩ := ho.2
    subst P'
    refine ⟨ht, hz, (V.polarized _ _ hy).basis, hf, hi, ha, hn.1, ?_⟩
    have h₁ := ho.1.2 W hsub (hlt t hw)
    rw [V.source_defect_point, V.source_defect_sdim] at h₁
    have h₂ := (hn.2.2 hy _ le_sup_right).trans (add_le_add_right hr _)
    have h₃ := Filtered.rank_mono (parabolicSpace V.label (H t))
      (inf_le_inf_right N (show fixedSpace (P t) ≤ fixedSpace (P t) ⊔ V.chartLieSpace hy from le_sup_left))
    dsimp only [P, H, x, g, Function.comp_apply, p] at h₁ h₂ h₃ ⊢
    omega
  have hpos : 0 ≤ p := by
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hT
    exact (Filtered.rank_nonneg _ _).trans ht.2.2.2.2.2.2.2
  have hk' : closure (range (fun t : T => k t)) = (Z : Set _) := by
    rw [show range (fun t : T => k t) = k '' T from (range_comp k Subtype.val).trans (by rw [Subtype.range_val])]
    exact (closure_minimal (image_subset_iff.mpr fun _ h => h.2.1) Z.isClosed).antisymm (hd T hT)
  have hP (J) (hJ : q < J.card) : IncidenceCount.Dependent (fun t : T => pack (P t)) b J := by
    obtain ⟨a, h₁, h₂, h₃, h₄⟩ := hb J hJ
    exact ⟨a, h₁, h₂, h₃, fun t => h₄ ⟨t.val, t.property.1⟩⟩
  have h := flag_dimension_le (w := V.weight) (N := N) (p := p.toNat)
    (V.polarized x x (V.covers x)).basis hn (fun t : T => k t) hk' (fun t : T => H t) hP
    (fun t => t.property.2.2.1) (fun t => t.property.2.2.2.1) (fun t => t.property.2.2.2.2.1)
    (fun t => t.property.2.2.2.2.2.1) (fun t => t.property.2.2.2.2.2.2.1)
    (fun t => by rw [Int.toNat_of_nonneg hpos]; exact t.property.2.2.2.2.2.2.2)
  change sdim Z ≤ sdim W + (q + p.toNat : ℕ) at h
  omega

/-- A nonconstant projection forces a strict rank bound on the joint plot. -/
theorem rank_drop (hk : (space B r).M.Plot k) (hz : Locus (B := space B r) k Z)
    (hl : l ≤ 𝓝 0) (hd : ∀ S ∈ l, (Z : Set (space B r).X) ⊆ closure (k '' S))
    (hf : FlagLift (V.pullback (regular B r)) matrix k)
    (hn : ∀ y ∈ (Z : Set (space B r).X), SolutionGraph.Normalized V.label
      (V.H (project (k 0)) (project (k 0))) (matrix y))
    (ho : ∀ᶠ t in l, point (project (k t)) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V (project (k 0)) {projector (k t)} (project (k t)))
    (hdep : DimAtMost l (fun t => pack (projector (k t))) q)
    (hne : ¬ ∀ᶠ t in 𝓝 0, project (k t) = project (k 0))
    {j : Fin (space B r).n} (hj : (space B r).M.rep (k 0) j ≠ 0) :
    ∀ᶠ t in 𝓝 0, Module.finrank ℂ (fderiv ℂ ((space B r).M.chart j ∘ k) t).toLinearMap.range < q := by
  obtain ⟨Q⟩ := B.exists_smoothPiece ((regular B r).imageClosure Z)
  obtain ⟨y, _⟩ := (whole Q.B.X).isIrreducible.1
  have hh := dimension_drop hk hz hl hd hf hn ho hdep hne Q y
  have h := lift_rank (V := V) (regular B r) (regular_matrix B r)
    SolutionGraph.unit hf hk hj hz Q y
  filter_upwards [h] with t ht
  omega

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph
