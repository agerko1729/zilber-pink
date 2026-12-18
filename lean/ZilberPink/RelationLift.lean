import ZilberPink.PlotLift

namespace ZilberPink.Coordinates

open Filter Module Set
open scoped Topology

/-- If countably many holomorphic relations cover an open set of
parameters, one of them admits a holomorphic solution near some
point of that set. -/
theorem lift_analytic_relation {k : ℕ} {ι : Type} [Countable ι] {d : ι → ℕ}
    {J : Type} [Fintype J] {U : (i : ι) → Set (Vec (d i))} {W : Set (Vec k)}
    {F : (i : ι) → Vec k × Vec (d i) → J → ℂ}
    (ho : IsOpen W) (hne : W.Nonempty) (hU : ∀ i, IsOpen (U i))
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) (W ×ˢ U i))
    (hcov : ∀ t ∈ W, ∃ i, ∃ u ∈ U i, F i (t, u) = 0) :
    ∃ t ∈ W, ∃ (i : ι) (q : Vec k → Vec (d i)), AnalyticAt ℂ q t ∧
      ∀ᶠ v in 𝓝 t, q v ∈ U i ∧ F i (v, q v) = 0 := by
  let m (i : ι) := finrank ℂ (Vec k × Vec (d i))
  let n := finrank ℂ (Vec k × (J → ℂ))
  let A (i : ι) : Vec (m i) ≃L[ℂ] Vec k × Vec (d i) :=
    (finBasis ℂ (Vec k × Vec (d i))).equivFun.symm.toContinuousLinearEquiv
  let B : (Vec k × (J → ℂ)) ≃L[ℂ] Vec n :=
    (finBasis ℂ (Vec k × (J → ℂ))).equivFun.toContinuousLinearEquiv
  let D (i : ι) := A i ⁻¹' (W ×ˢ U i)
  let f (i : ι) (v : Vec (m i)) := B ((A i v).1, F i (A i v))
  let g (t : Vec k) := B (t, 0)
  have hs (i : ι) : SectionCover (f i) (D i) (f i '' D i) := by
    refine analytic_sectionCover ((ho.prod (hU i)).preimage (A i).continuous) fun v hv => ?_
    have hA := (A i).toContinuousLinearMap.analyticAt v
    exact (B.toContinuousLinearMap.analyticAt _).comp
      ((analyticAt_fst.comp hA).prod ((hF i _ hv).comp hA))
  have hg : AnalyticOnNhd ℂ g W := fun t _ =>
    (B.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.prod analyticAt_const)
  have hm : MapsTo g W (⋃ i, f i '' D i) := by
    intro t ht
    obtain ⟨i, u, hu, he⟩ := hcov t ht
    refine mem_iUnion.mpr ⟨i, (A i).symm (t, u), ?_, ?_⟩
    · change A i ((A i).symm (t, u)) ∈ W ×ˢ U i
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨ht, hu⟩
    · simp only [f, ContinuousLinearEquiv.apply_symm_apply, he, g]
  obtain ⟨t, ht, i, p, hp, he⟩ := lift_in_sections hs ho hne hg hm
  let q := fun v => (A i (p v)).2
  refine ⟨t, ht, i, q, analyticAt_snd.comp (((A i).toContinuousLinearMap.analyticAt _).comp hp), ?_⟩
  filter_upwards [he] with v hv
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (B.injective hv.2)
  have hpair : A i (p v) = (v, q v) := Prod.ext h₁ rfl
  exact ⟨hv.1.2, hpair ▸ h₂⟩

end ZilberPink.Coordinates
