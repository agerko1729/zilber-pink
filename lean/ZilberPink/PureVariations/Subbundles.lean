import ZilberPink.PureVariations.Variations

/-!
# Holomorphic filtration subbundles on a smooth base

The section germs in the base test are defined on the base itself.
Plots in this test only specify directions of differentiation. For a
pure polarized filtration the base test is equivalent to the test on
all pullbacks. Opposition controls the ranks when extending a basis.
-/

namespace ZilberPink.Coordinates.PureVariations
open Function Set Filter Module TopologicalSpace LatticeSheaf
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {G : X → ℤ → Set (Vec r)} {x : X}

/-- Holomorphic generation and Griffiths transversality for germs of
sections on the base in a fixed flat marking. -/
structure HorizontalGerm (M : ProjectiveModel X n) (G : X → ℤ → Set (Vec r)) (x : X) : Prop where
  generated : ∀ p v, v ∈ G x p → ∃ f : X → Vec r,
    M.GermAnalytic f x ∧ f x = v ∧ M.Near x (fun y => f y ∈ G y p)
  transverse : ∀ (p : ℤ) (f : X → Vec r), M.GermAnalytic f x →
    M.Near x (fun y => f y ∈ G y p) → ∀ {d : ℕ} {g : Vec d → X},
    M.Plot g → g 0 = x → ∀ v, fderiv ℂ (f ∘ g) 0 v ∈ G x (p - 1)

private theorem near_parameters (L : M.LocalPlot univ x d) {P : X → Vec d → Prop}
    (h : ∀ᶠ t in 𝓝 0, P (L.g t) t) : M.Near x (fun y => P y (L.q (M.chart L.j y))) := by
  have ht : Tendsto (L.q ∘ M.chart L.j ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [comp_apply, ProjectiveModel.value_point, L.origin] using
      L.germAnalytic_parameters.continuousAt.tendsto
  exact (L.recovers.and ((M.eventually_point_iff _ _).mp (ht.eventually h))).mono
    fun y hy => by simpa only [comp_apply, ProjectiveModel.value_point, (hy.1 (mem_univ y)).2] using hy.2

theorem horizontalGerm_of_localPlot (L : M.LocalPlot univ x d)
    (h : HorizontalSteps (fun t => G (L.g t))) : HorizontalGerm M G x := by
  constructor
  · intro p v hv
    obtain ⟨f, hf, he, hm⟩ := h.generated p v (by rw [L.center]; exact hv)
    refine ⟨f ∘ L.q ∘ M.chart L.j, L.germAnalytic_parameters.comp ?_, ?_, ?_⟩
    · simpa only [comp_apply, L.origin] using hf
    · simpa only [comp_apply, L.origin] using he
    exact near_parameters L (P := fun y t => f t ∈ G y p) hm
  intro p f ha hm k g hg he v
  subst x
  let q := L.q ∘ M.chart L.j ∘ g
  have hq : AnalyticAt ℂ q 0 := L.germAnalytic_parameters.plot hg
  have hz : q 0 = 0 := L.origin
  have hf := (L.center.symm ▸ ha).plot L.plot
  have he : f ∘ g =ᶠ[𝓝 0] (f ∘ L.g) ∘ q :=
    (L.factor hg (Eventually.of_forall fun _ => mem_univ _)).2.2.mono fun _ h => congrArg f h
  rw [he.fderiv_eq, fderiv_comp 0 (hz.symm ▸ hf.differentiableAt) hq.differentiableAt,
    ContinuousLinearMap.comp_apply, hz]
  have ht := h.transverse p (f ∘ L.g) hf (L.plot.eventually_of_near (L.center.symm ▸ hm))
    (fderiv ℂ q 0 v)
  rwa [L.center] at ht

/-- For arbitrary steps, the base test is exactly the test in a two-sided local chart. -/
theorem horizontalGerm_iff_immersedPlot [IrreducibleSpace X] (L : M.ImmersedPlot (whole X) x d) :
    HorizontalGerm M G x ↔ HorizontalSteps (fun t => G (L.g t)) := by
  refine ⟨fun h => ⟨?_, ?_⟩, horizontalGerm_of_localPlot L.toLocalPlot⟩
  · intro p v hv
    rw [L.center] at hv
    obtain ⟨f, hf, he, hm⟩ := h.generated p v hv
    exact ⟨f ∘ L.g, (L.center.symm ▸ hf).plot L.plot, (congrArg f L.center).trans he,
      L.plot.eventually_of_near (L.center.symm ▸ hm)⟩
  intro p f hf hm v
  let b := f ∘ L.q ∘ M.chart L.j
  have hb : M.GermAnalytic b x := L.toLocalPlot.germAnalytic_parameters.comp
    (by simpa only [comp_apply, L.origin] using hf)
  have hn : M.Near x (fun y => b y ∈ G y p) :=
    near_parameters L.toLocalPlot (P := fun y t => f t ∈ G y p) hm
  have he : b ∘ L.g =ᶠ[𝓝 0] f := L.eventually_parameters.mono fun _ ht => congrArg f ht
  have ht := h.transverse p b hb hn L.plot L.center v
  rw [he.fderiv_eq] at ht
  rwa [L.center]

theorem horizontalGerm_of_plots [IrreducibleSpace X] (hs : M.Smooth)
    (h : ∀ {d : ℕ} {g : Vec d → X}, M.Plot g → g 0 = x → HorizontalSteps (fun t => G (g t))) :
    HorizontalGerm M G x := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  exact horizontalGerm_of_localPlot L (h L.plot L.center)

variable {w : ℤ} {a b : Fin r → ℤ} {Q R : Matrix (Fin r) (Fin r) ℚ} {A B C : Mat r}

/-- The inequalities for two opposite steps force equality in both. -/
private theorem steps_eq (hB : Polarized w a Q B) (hC : Polarized w b R C)
    (hd : A.det ≠ 0) (he : ∀ i, A.col i ∈ step b C (a i)) :
    ∀ p, step a A p = step b C p := by
  have hl (p : ℤ) : stepSpace a A p ≤ stepSpace b C p := by
    rintro _ ⟨u, hu, rfl⟩
    have hv : A.mulVec u = ∑ i, u i • A.col i := by
      funext k
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hv]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : p ≤ a i
    · exact (stepSpace b C p).smul_mem _ ((isPolarized_of_frame hC (F := stepSpace b C)
        (fun _ => rfl)).opposed.antitone hi (he i))
    simp [hu i hi]
  have hr (p : ℤ) : finrank ℂ (stepSpace a A p) = finrank ℂ (stepSpace a B p) := by
    rw [JointCusp.Corner.step_rank a p hd, JointCusp.Corner.step_rank a p hB.basis]
  intro p
  have hs : stepSpace a A p = stepSpace b C p := by
    apply Submodule.eq_of_le_of_finrank_le (hl p)
    have h := Submodule.finrank_mono (hl (w + 1 - p))
    rw [hr] at h ⊢
    have h₁ := WeightEstimate.finrank_steps hB.basis hB p
    have h₂ := WeightEstimate.finrank_steps hC.basis hC p
    omega
  exact congrArg (fun U : Submodule ℂ (Vec r) => (U : Set (Vec r))) hs

/-- A section of a pullback need not descend to the base. A common
horizontal frame obtained by extending the center's columns handles
all sections of the pullback. -/
theorem HorizontalGerm.plot (h : HorizontalGerm M G x)
    (hp : M.Near x fun y => ∃ (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B ∧
      ∀ p, step a B p = G y p)
    {g : Vec d → X} (hg : M.Plot g) (he : g 0 = x) :
    HorizontalSteps (fun t => G (g t)) := by
  subst x
  obtain ⟨a, B, hB, hstep⟩ := hp.self
  choose f hf hv hm using fun j =>
    h.generated (a j) (B.col j) ((hstep (a j)).subset (column_mem_step a B j))
  let A : Vec d → Mat r := fun t i j => f j (g t) i
  have h₀ : A 0 = B := funext fun i => funext fun j => congrFun (hv j) i
  have ha (i j) : AnalyticAt ℂ (fun t => A t i j) 0 := analyticAt_pi_iff.mp ((hf j).plot hg) i
  have hd := (analytic_det_frame ha).continuousAt.eventually_ne (h₀.symm ▸ hB.basis)
  have hflags : ∀ᶠ t in 𝓝 0, ∀ p, step a (A t) p = G (g t) p := by
    filter_upwards [hd, hg.eventually_of_near hp, eventually_all.mpr fun j => hg.eventually_of_near (hm j)]
      with t ht hy hc
    obtain ⟨b, C, hC, he⟩ := hy
    have hh := steps_eq hB hC ht (fun j => (he _).symm.subset (hc j))
    exact fun p => (hh p).trans (he p)
  have hA : HorizontalFrame a A A := by
    refine ⟨ha, hd.mono (fun _ ht => ⟨ht, fun _ => rfl⟩), ?_⟩
    intro v j
    have ht : (fun i => tangent A v i j) = fderiv ℂ (f j ∘ g) 0 v :=
      funext fun i => DFunLike.congr_fun (fderiv_apply ((hf j).plot hg).differentiableAt i) v
    rw [ht, h₀, hstep]
    exact h.transverse (a j) (f j) (hf j) (hm j) hg rfl v
  exact (horizontalSteps_iff.mpr ⟨hA.generated, hA.sections⟩).congr (hflags.mono fun _ he => funext he)

variable {S : M.analyticBase.Presheaf AddCommGrpCat.{0}}

/-- Test sections on the base in every integral marking. -/
def HorizontalOnBase (F : StalkSteps S) : Prop :=
  ∀ {U : Opens M.analyticBase} {r : ℕ} (P : Marking S r U) (x : X), M.point x ∈ U →
    HorizontalGerm M (fun y => markedStep F P (M.point y)) x

/-- Test sections of the pullback filtration along every holomorphic plot. -/
def HorizontalOnPlots (F : StalkSteps S) : Prop :=
  ∀ {U : Opens M.analyticBase} {r : ℕ} (P : Marking S r U)
    {d : ℕ} {g : Vec d → M.analyticBase}, M.Plot (M.value ∘ g) → g 0 ∈ U →
    HorizontalSteps (fun t => markedStep F P (g t))

theorem HorizontalOnPlots.onBase [IrreducibleSpace X] (hs : M.Smooth) {F : StalkSteps S}
    (h : HorizontalOnPlots F) : HorizontalOnBase F := by
  intro U r P x hx
  apply horizontalGerm_of_plots hs
  intro d g hg he
  exact h P (g := M.point ∘ g) hg (by rw [comp_apply, he]; exact hx)

theorem HorizontalOnBase.onPlots {F : StalkSteps S} (h : HorizontalOnBase F)
    {q : Forms S} (hq : Flat q) (hp : ∀ y, Polarizes w (F y) (q y)) :
    HorizontalOnPlots F := by
  intro U r P d g hg hx
  obtain ⟨Q, hQ⟩ := hq.near P hx
  have hk : ∀ᶠ y in 𝓝 (g 0), ∃ (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B ∧
      ∀ p, step a B p = markedStep F P y p := by
    filter_upwards [U.isOpen.mem_nhds hx, hQ] with y hy hq'
    obtain ⟨a, B, hB, he⟩ := ((polarizes_iff P hy (hq' hy) (F y) w).mp (hp y)).exists_frame
    exact ⟨a, B, hB, fun p => (he p).trans (markedStep_eq F P hy p).symm⟩
  exact (h P (M.value (g 0)) hx).plot ((M.eventually_point_iff _ _).mp hk) hg rfl

theorem horizontal_iff_on_base [IrreducibleSpace X] (hs : M.Smooth) (F : StalkSteps S)
    {q : Forms S} (hq : Flat q) (hp : ∀ y, Polarizes w (F y) (q y)) :
    HorizontalOnPlots F ↔ HorizontalOnBase F :=
  ⟨HorizontalOnPlots.onBase hs, fun h => h.onPlots hq hp⟩

/-- In the definition of a polarizable variation the test on all plots can
be replaced by the holomorphic section and connection conditions on the base. -/
theorem isVariation_iff_on_base [IrreducibleSpace X] (hs : M.Smooth)
    (D : FilteredLattice (modelSpace M)) :
    IsVariation D ↔
      (∀ x : M.analyticBase, ∃ (r : ℕ) (U : Opens M.analyticBase),
        x ∈ U ∧ Nonempty (ConstantOn D.lattice.presheaf r U)) ∧
      (∃ q : Forms D.lattice.presheaf, Flat q ∧ ∀ x, Polarizes D.weight (D.F x) (q x)) ∧
      HorizontalOnBase (M := M) D.F := by
  constructor
  · intro h
    exact ⟨h.locallyFree, h.polarizable, HorizontalOnPlots.onBase hs h.horizontal⟩
  rintro ⟨hl, ⟨q, hq, hp⟩, hh⟩
  exact ⟨hl, ⟨q, hq, hp⟩, hh.onPlots hq hp⟩

/-- In any marking, one holomorphic basis on an open neighborhood simultaneously
spans every filtration step by the columns of the corresponding indices.
It satisfies Griffiths transversality at every point of that neighborhood. -/
theorem exists_base_frame [IrreducibleSpace X] (hs : M.Smooth) (D : StalkVariation M r)
    {U : Opens M.analyticBase} (P : Marking D.lattice.presheaf r U) (hx : M.point x ∈ U) :
    ∃ (V : Opens M.analyticBase) (A : X → Mat r), M.point x ∈ V ∧ V ≤ U ∧
      (∀ y, M.point y ∈ V → (A y).det ≠ 0 ∧
        (∀ j, M.GermAnalytic (fun z => (A z).col j) y) ∧
        (∀ p, step D.label (A y) p = markedStep D.F P (M.point y) p)) ∧
      (∀ {d : ℕ} {g : Vec d → X}, M.Plot g → M.point (g 0) ∈ V →
        HorizontalFrame D.label (A ∘ g) (A ∘ g)) := by
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨B, hB, he⟩ := exists_horizontal_frame D P L.plot (by rw [L.center]; exact hx)
  let A := B ∘ L.q ∘ M.chart L.j
  have ha (j : Fin r) : M.GermAnalytic (fun z => (A z).col j) x := by
    apply L.germAnalytic_parameters.comp (a := fun t => (B t).col j)
    rw [comp_apply, L.origin]
    exact analyticAt_pi_iff.mpr fun i => hB.analytic i j
  have ht : M.Near x fun y => (A y).det ≠ 0 ∧
      ∀ p, step D.label (A y) p = markedStep D.F P (M.point y) p :=
    near_parameters L (P := fun y t => (B t).det ≠ 0 ∧
      ∀ p, step D.label (B t) p = markedStep D.F P (M.point y) p)
        ((hB.flags.mono fun _ h => h.1).and he)
  have hy : ∀ᶠ z in 𝓝 (M.point x), z ∈ U ∧ (A (M.value z)).det ≠ 0 ∧
      (∀ j, M.GermAnalytic (fun u => (A u).col j) (M.value z)) ∧
      (∀ p, step D.label (A (M.value z)) p = markedStep D.F P z p) := by
    have h' (j : Fin r) : ∀ᶠ z in 𝓝 (M.point x),
        M.GermAnalytic (fun u => (A u).col j) (M.value z) :=
      (M.eventually_point_iff _ _).mpr (ha j).near
    have ht' : ∀ᶠ z in 𝓝 (M.point x), (A (M.value z)).det ≠ 0 ∧
        ∀ p, step D.label (A (M.value z)) p = markedStep D.F P z p :=
      (M.eventually_point_iff _ _).mpr ht
    filter_upwards [U.isOpen.mem_nhds hx, eventually_all.mpr h', ht'] with z hz hh ht
    exact ⟨hz, ht.1, hh, ht.2⟩
  obtain ⟨W, hW, ho, hw⟩ := mem_nhds_iff.mp hy
  refine ⟨⟨W, ho⟩, A, hw, fun _ h => (hW h).1, fun _ h => (hW h).2, ?_⟩
  intro d g hg h
  have hh : ∀ᶠ t in 𝓝 0, M.point (g t) ∈ W := hg.continuousAt_point.tendsto.eventually (ho.mem_nhds h)
  have hc (j : Fin r) : AnalyticAt ℂ (fun t => (A (g t)).col j) 0 := ((hW h).2.2.1 j).plot hg
  refine ⟨fun i j => analyticAt_pi_iff.mp (hc j) i, hh.mono (fun _ h' =>
    ⟨(hW h').2.1, fun _ => rfl⟩), ?_⟩
  intro v j
  have hder : (fun i => tangent (A ∘ g) v i j) = fderiv ℂ (fun t => (A (g t)).col j) 0 v :=
    funext fun i => DFunLike.congr_fun (fderiv_apply (hc j).differentiableAt i) v
  rw [hder, comp_apply]
  apply ((hW h).2.2.2 _).symm.subset
  apply (horizontal_steps D P hg (hW h).1).transverse (D.label j) _ (hc j) _ v
  exact hh.mono fun t ht => ((hW ht).2.2.2 _).subset (column_mem_step _ _ _)

end
end ZilberPink.Coordinates.PureVariations
