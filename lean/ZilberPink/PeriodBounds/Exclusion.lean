import ZilberPink.PeriodBounds.Arcs
import ZilberPink.RelativeMaximalPoints

/-! # Curve families of orbit witnesses -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge GradeProjection SolutionGraph
open scoped Topology
noncomputable section
variable {B : ModelObj} {r e : ℕ} {V : Variation B.M r} {D : Set (Mat (r*r))}

/-- Every coordinate projection involving at least two entries satisfies
a nonzero polynomial relation on the given set of matrices. -/
def CurveParameters (D : Set (Mat (r*r))) : Prop :=
  ∃ b, ∀ J, 1 < J.card → IncidenceCount.Dependent (fun t : D => pack t.val) b J

/-- The fixed space contains the grading. Adjoining this space to the
point Lie algebra adds no moving flag directions. -/
def Represents (V : Variation B.M r) (i : B.X) (D : Set (Mat (r*r))) (y : B.X) : Prop :=
  ∃ (hy : y ∈ V.patch i) (P : Mat (r*r)), P ∈ D ∧ P * P = P ∧
    grade V.weight V.label (V.H i y) ∈ fixedSpace P ∧
    Filtered.rank (parabolicSpace V.label (V.H i y)) (fixedSpace P ⊔ V.chartLieSpace hy) ≤ V.pointOrbitRank y

theorem CurveParameters.of_sdim {C : ModelObj} {Y : Subvariety C.X} {A : C.X → Mat (r*r)}
    (hY : sdim Y ≤ 1) (hA : RegularMatrix C A) : CurveParameters (A '' (Y : Set C.X)) := by
  have hh : ∀ i, Scalar C (fun y => pack (A y) i) := fun i => hA _ _
  obtain ⟨b,hb⟩ := dependent_of_sdim_image (d := 1) hh hY
  refine ⟨b, hb _ ?_⟩
  rintro _ ⟨⟨_,t,ht,rfl⟩,rfl⟩
  exact mem_image_of_mem _ ht

private theorem CurveParameters.sample (h : CurveParameters D) {I : Type} (P : I → Mat (r*r))
    (hp : ∀ i, P i ∈ D) :
    ∃ b, ∀ J, 1 < J.card → IncidenceCount.Dependent (fun t => pack (P t)) b J := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun J hJ => ?_⟩
  obtain ⟨q,hq,hd,hv,hz⟩ := hb J hJ
  exact ⟨q,hq,hd,hv,fun i => hz ⟨P i,hp i⟩⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Isolation in the product of a marking chart and a curve of projectors

The center supplies a strict rank bound. Nearby projectors need only
have bracket-closed image containing the actual Hodge grading. We allow
arbitrary samples in the incidence relation, without any regularity or
optimality assumption at the neighboring points.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter GradeProjection SolutionGraph
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {D : Set (Mat (r*r))} {x : B.X} {P₀ : Mat (r*r)}

/-- Resolve the base projection of an accumulating sample. The projector
neighborhood can then be chosen using the monodromy of its algebraic locus. -/
private theorem exclude_of_rank {l : Filter (Mat (r*r))} {R : B.X → Mat (r*r) → Prop}
    (hD : CurveParameters D)
    (hr : ∀ {e : ℕ} (g : Vec e → B.X), B.M.Plot g → g 0 = x →
      ∀ W, Locus g W → point x < W → W ≤ Y → ∀ (Q : SmoothPiece B W) (z : Q.B.X),
      ∃ N : Submodule ℂ (Mat r), ∃ U ∈ l, ∀ᶠ t in 𝓝 0,
        grade V.weight V.label (V.H x (g t)) - grade V.weight V.label (V.H x x) ∈ N ∧
        ∀ P ∈ U, R (g t) P → P * P = P ∧ grade V.weight V.label (V.H x (g t)) ∈ fixedSpace P ∧
          Filtered.rank (parabolicSpace V.label (V.H x (g t))) (fixedSpace P ⊓ N) + sdim W <
            (V.pullback Q.regular).monodromyOrbitRank z) :
    ∃ U ∈ l, B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ P ∈ U, P ∈ D → R y P → y = x) := by
  obtain ⟨A⟩ := B.smooth.2.exists_local_plot x
  let n := (Order.height (whole B.X)).toNat
  let bad (y : B.X) (P : Mat (r*r)) := y ∈ (Y : Set B.X) ∧ y ≠ x ∧ P ∈ D ∧ R y P
  let L := 𝓝 (0 : Vec n) ×ˢ l
  let S := {w : Vec n × Mat (r*r) | bad (A.g w.1) w.2}
  by_cases hfr : ∃ᶠ w in L, w ∈ S
  swap
  · obtain ⟨T, hT, U, hU, hs⟩ := mem_prod_iff.mp (not_frequently.mp hfr)
    refine ⟨U, hU, A.near_of_eventually ?_⟩
    filter_upwards [hT] with t ht hy P hP hPD hR
    exact Classical.byContradiction fun hn => hs (show (t,P) ∈ T ×ˢ U from ⟨ht,hP⟩) ⟨hy,hn,hPD,hR⟩
  haveI : (L ⊓ principal S).NeBot := frequently_iff_neBot.mp hfr
  let F := Ultrafilter.of (L ⊓ principal S)
  have hF : (F : Filter _) ≤ L := (Ultrafilter.of_le _).trans inf_le_left
  have hS : S ∈ (F : Filter _) := le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  obtain ⟨a, ha, he, hf, _, hn⟩ := flag_of_plot V A.plot
  obtain ⟨e, s, G, Z, hs, h₀, hG, hmap, hk, hz, hd⟩ :=
    dense_sample (B := space B r) (F := F.map Prod.fst) ha (tendsto_fst.mono_left hF)
  let k := a ∘ s
  let g := project ∘ k
  let f := regular B r
  let W := f.imageClosure Z
  have hc : g 0 = x := by change (project ∘ a) (s 0) = x; rw [he, h₀, A.center]
  have ht : Tendsto s (𝓝 0) (𝓝 0) := h₀ ▸ hs.continuousAt.tendsto
  have hw : Locus g W := hz.image f
  have sample (U : Set (Mat (r*r))) (hu : U ∈ l) :
      ∀ᶠ t in (G : Filter _), ∃ P ∈ U, bad (g t) P := by
    have h : ∀ᶠ t in (F.map Prod.fst : Filter _), ∃ P ∈ U, bad ((project ∘ a) t) P := by
      rw [he]
      change ∀ᶠ w in (F : Filter (Vec n × Mat (r*r))), ∃ P ∈ U, bad (A.g w.1) P
      filter_upwards [hS, (tendsto_snd.mono_left hF).eventually hu] with w hw hu
      exact ⟨w.2, hu, hw⟩
    rw [← hmap] at h
    exact h
  have hY : {t | g t ∈ (Y : Set B.X)} ∈ (G : Filter _) :=
    (sample univ univ_mem).mono fun _ ⟨_, _, h⟩ => h.1
  have hsub : W ≤ Y := by
    have h : (Z : Set (space B r).X) ⊆ project ⁻¹' (Y : Set B.X) :=
      (hd _ hY).trans (closure_minimal (image_subset_iff.mpr Subset.rfl) (Y.isClosed.preimage f.continuous))
    exact closure_minimal (image_subset_iff.mpr h) Y.isClosed
  have hne : ∀ᶠ t in (G : Filter _), g t ≠ x := (sample univ univ_mem).mono fun _ ⟨_, _, h⟩ => h.2.1
  have hlt : point x < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr (hc ▸ hw.lands.self_of_nhds)) fun he => ?_
    obtain ⟨t, hn, hw⟩ := (hne.and (hw.lands.filter_mono hG)).exists
    exact hn (he.ge hw)
  have hf' : FlagLift (V.pullback f) matrix k := by
    unfold FlagLift
    simp only [k, Function.comp_apply, h₀]
    exact ht.eventually hf
  have hn' : ∀ y ∈ (Z : Set (space B r).X), Normalized V.label (V.H x x) (matrix y) :=
    hz.minimal _ (normalized_closed B _ _) (ht.eventually (A.center ▸ hn))
  have hnc : ¬ ∀ᶠ t in 𝓝 0, k t = k 0 := by
    intro h
    obtain ⟨t, hn, he⟩ := (hne.and (h.filter_mono hG)).exists
    exact hn ((congrArg project he).trans hc)
  obtain ⟨m, q, M, hm, hq, hi, hZ, hM, hu, hfl⟩ := hf'.exists_immersive hk hz hnc (regular_matrix B r) unit
  obtain ⟨Q⟩ := B.exists_smoothPiece W
  obtain ⟨z, _⟩ := (whole Q.B.X).isIrreducible.1
  have hlo := lift_bound f hM hu hq hi hfl hZ (hZ.image f) Q z
  have hg : B.M.Plot g := f.preservesPlots hk
  obtain ⟨N, U, hU, hN⟩ := hr g hg hc W hw hlt hsub Q z
  let p := (V.pullback Q.regular).monodromyOrbitRank z - sdim W - 1
  let H := fun t => V.H x (g t)
  let T := {t | k t ∈ (Z : Set _) ∧ (H t).det ≠ 0 ∧
    (∀ j, step V.label (matrix (k t)) j = step V.label (H t) j) ∧
    grade V.weight V.label (H t) - grade V.weight V.label (V.H x x) ∈ N ∧
    ∃ P ∈ D, P * P = P ∧ grade V.weight V.label (H t) ∈ fixedSpace P ∧
      Filtered.rank (parabolicSpace V.label (H t)) (fixedSpace P ⊓ N) ≤ p}
  have hT : T ∈ (G : Filter _) := by
    have hpatch := hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))
    rw [hc] at hpatch
    filter_upwards [hz.lands.filter_mono hG, hf'.filter_mono hG, hpatch.filter_mono hG,
      hN.filter_mono hG, sample U hU] with t hZ hf hv hN h
    obtain ⟨P, hP, _, _, hD, hR⟩ := h
    obtain ⟨hi, hgr, hlt⟩ := hN.2 P hP hR
    refine ⟨hZ, (V.polarized _ _ hv).basis, ?_, hN.1, P, hD, hi, hgr, ?_⟩
    · change ∀ j, step V.label (matrix (k t)) j = step V.label (V.H (g 0) (g t)) j at hf
      rwa [hc] at hf
    · unfold H p; omega
  have hdk : closure (range (fun t : T => k t)) = (Z : Set _) := by
    rw [show range (fun t : T => k t) = k '' T from (range_comp k Subtype.val).trans (by rw [Subtype.range_val])]
    exact (closure_minimal (image_subset_iff.mpr fun _ h => h.1) Z.isClosed).antisymm (hd T hT)
  choose P hP hi ha hp using fun t : T => t.property.2.2.2.2
  have hpos : 0 ≤ p := by
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hT
    exact (Filtered.rank_nonneg _ _).trans (hp ⟨t,ht⟩)
  obtain ⟨b,hb⟩ := CurveParameters.sample hD P hP
  have hle := flag_dimension_le (w := V.weight) (N := N) (p := p.toNat)
    (V.polarized x x (V.covers x)).basis hn' (fun t : T => k t) hdk P (fun t : T => H t) hb
    (fun t => t.property.2.1) (fun t => t.property.2.2.1) hi ha (fun t => t.property.2.2.2.1)
    (fun t => by rw [Int.toNat_of_nonneg hpos]; exact hp t)
  change sdim Z ≤ sdim W + (1 + p.toNat : ℕ) at hle
  omega

theorem local_exclusion (hD : CurveParameters D)
    (hc : ∀ W ≤ Y, point x < W →
      Filtered.rank (parabolicSpace V.label (V.H x x)) (fixedSpace P₀ ⊔ V.pointLieSpace x) < V.data.e W) :
    ∃ U ∈ 𝓝 P₀, B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ P ∈ U, P ∈ D → Witness V x y P → y = x) := by
  apply exclude_of_rank (V := V) hD
  intro e g hg h0 W hw hlt hsub Q z
  subst x
  obtain ⟨N, hN⟩ := plot_moving_loss V hg hw Q z
  let F := parabolicSpace V.label (V.H (g 0) (g 0))
  let K := fixedSpace P₀ ⊔ V.pointLieSpace (g 0)
  have hr : Filtered.rank F (fixedSpace P₀ ⊓ N) + sdim W < (V.pullback Q.regular).monodromyOrbitRank z := by
    have h₁ := hN.self_of_nhds.2.2 (V.covers (g 0)) K le_sup_right
    have h₂ := hc W hsub hlt
    have h₃ := Filtered.rank_mono F (inf_le_inf_right N (show fixedSpace P₀ ≤ K from le_sup_left))
    change Filtered.rank F (K ⊓ N) + _ ≤ _ + Filtered.rank F K at h₁
    change Filtered.rank F K < V.data.a W - sdim W at h₂
    omega
  let S := {u : Vec e × Mat (r*r) | Witness V (g 0) (g u.1) u.2}
  let l := 𝓝[S] ((0 : Vec e),P₀)
  have ht : Tendsto Prod.fst l (𝓝 (0 : Vec e)) := continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto Prod.snd l (𝓝 P₀) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let H t := V.H (g 0) (g t)
  have ha : ContinuousAt (fun t => grade V.weight V.label (H t)) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (V.grade_analyticAt hg (V.covers (g 0)) i j).continuousAt
  have hdet : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0 :=
    (hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))).mono fun t ht => (V.polarized _ _ ht).basis
  have h : ∀ᶠ u in l, Filtered.rank (parabolicSpace V.label (H u.1)) (fixedSpace u.2 ⊓ N) ≤
      Filtered.rank F (fixedSpace P₀ ⊓ N) := by
    apply eventually_rank_fixed_le N (ht.eventually hdet) hdet.self_of_nhds (ha.tendsto.comp ht) hp
    filter_upwards [self_mem_nhdsWithin, ht.eventually hN] with u hu hn X hX
    exact ⟨hu.2.2 _ hu.2.1 _ hX.1, hn.2.1 _ hX.2⟩
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_nhds_prod_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨N, U, hU, ?_⟩
  filter_upwards [hN, hT] with t hn ht
  refine ⟨hn.1, fun P hp hw => ⟨hw.1, hw.2.1, ?_⟩⟩
  have hh := hTU (show (t,P) ∈ T ×ˢ U from ⟨ht,hp⟩) hw
  exact (add_le_add_left hh _).trans_lt hr

theorem optimal_exclusion (hD : CurveParameters D) (ho : point x ∈ optima V.data.e (inside (Y : Set B.X)))
    (hc : Filtered.rank (parabolicSpace V.label (V.H x x)) (fixedSpace P₀ ⊔ V.pointLieSpace x) ≤ V.pointOrbitRank x) :
    ∃ U ∈ 𝓝 P₀, B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ P ∈ U, P ∈ D → Witness V x y P → y = x) := by
  apply local_exclusion hD
  intro W hW hx
  have h := ho.2 W hW hx
  rw [V.source_defect_point] at h
  exact hc.trans_lt h

/-- A maximal drop permits a center rank anywhere below the defect of the input. -/
theorem maximal_exclusion (hD : CurveParameters D) (ho : x ∈ V.maximalDropsIn Y)
    (hc : Filtered.rank (parabolicSpace V.label (V.H x x)) (fixedSpace P₀ ⊔ V.pointLieSpace x) < V.data.e Y) :
    ∃ U ∈ 𝓝 P₀, B.M.Near x (fun y => y ∈ (Y : Set B.X) → ∀ P ∈ U, P ∈ D → Witness V x y P → y = x) :=
  local_exclusion hD fun W hW hx => hc.trans_le (le_of_not_gt fun he => hx.ne' (ho.2.2 W hW (hx.le rfl) he))

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter GradeProjection
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {D : Set (Mat (r*r))}

/-- With optimality and exact-rank witnesses at the sampled points, no
limit is required for the projectors. The center can be arbitrary. -/
theorem local_finite (x : B.X) (hD : CurveParameters D) :
    B.M.Near x (fun y => point y ∈ optima V.data.e (inside (Y : Set B.X)) →
      Represents V x D y → y = x) := by
  let R y P := point y ∈ optima V.data.e (inside (Y : Set B.X)) ∧ Represents V x {P} y
  obtain ⟨U, hU, h⟩ := exclude_of_rank (V := V) (Y := Y) (x := x) (R := R) (l := ⊤) hD (by
    intro e g hg h0 W hw hlt hsub Q z
    subst x
    obtain ⟨N, hN⟩ := plot_moving_loss V hg hw Q z
    refine ⟨N, univ, univ_mem, ?_⟩
    filter_upwards [hw.lands, hN] with t ht hn
    refine ⟨hn.1, ?_⟩
    rintro P _ ⟨ho, hy, P', hP, hi, ha, hr⟩
    subst P'
    refine ⟨hi, ha, ?_⟩
    have hlt' : point (g t) < W := by
      refine lt_of_le_of_ne (singleton_subset_iff.mpr ht) fun he => ?_
      have h : g 0 = g t := he.ge (hlt.le rfl)
      exact hlt.ne (h.symm ▸ he)
    have h₁ := ho.2 W hsub hlt'
    rw [V.source_defect_point, V.source_defect_sdim] at h₁
    have h₂ := (hn.2.2 hy _ le_sup_right).trans (add_le_add_right hr _)
    have h₃ := Filtered.rank_mono (parabolicSpace V.label (V.H (g 0) (g t)))
      (inf_le_inf_right N (show fixedSpace P ≤ fixedSpace P ⊔ V.chartLieSpace hy from le_sup_left))
    omega)
  refine h.mono fun y hy ho hr => ?_
  obtain ⟨hi, P, hp, he⟩ := hr
  exact hy (ho.1 rfl) P (eventually_top.mp hU P) hp ⟨ho, hi, P, rfl, he⟩

end
end ZilberPink.Coordinates.HorizontalDimension
