import ZilberPink.PeriodSectionChart

/-!
# The period regularity test is equivalent to smoothness for the analytic sheaf
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
  {A : Set (DomainQuotient Γ D)} {x : A} {d k : ℕ}

variable (h : ∀ y : A, ∃ k, Nonempty (EmbeddingChart y.1 k))

theorem regular_iff_sections : Regular A x.1 k ↔ (functions A h).Regular x k := by
  refine ⟨regular_sections h,?_⟩
  rintro ⟨f,g,hf,hg,he,hi⟩
  let H := functions A h
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by
    have hd := hi.self_of_nhds.2.2.1
    rwa [hf,ContinuousAt,hg] at hd
  have hs (v : A → ℂ) : H.test x v ↔ AnalyticAt ℂ (v ∘ g) 0 := by
    rw [H.test_iff_sections,hi.self_of_nhds.2.2.2,hf]
  obtain ⟨d,⟨L⟩⟩ := h x
  have hu (i : Fin k) : FactorsAt (B := TopCat.of A) (L.coord ∘ Subtype.val) x (fun y => f y i) := by
    apply (L.relative_iff L.mem _).mp
    apply (hs _).mpr
    exact (analyticAt_pi_iff.mp analyticAt_id i).congr (he.mono fun t h => congrFun h.symm i)
  choose q hq hh using hu
  let F := fun t => fun i => q i t
  let v := F ∘ L.coord
  have hv : Holomorphic A x.1 v :=
    ((L.holomorphic _ L.mem).mono (subset_univ _)).comp x.2 (analyticAt_pi_iff.mpr hq)
  have hw : v ∘ Subtype.val =ᶠ[𝓝 x] f := (eventually_all.mpr hh).mono fun _ h => funext h
  refine ⟨v,Subtype.val ∘ g,hv,?_,hw.self_of_nhds.trans hf,congrArg Subtype.val hg,?_,?_,?_⟩
  · change Tendsto _ _ (𝓝 (g 0).val)
    rw [hg]
    exact (continuous_subtype_val.tendsto x).comp ht
  · filter_upwards [ht.eventually hw,he] with t h h'
    exact ⟨(g t).2,h.trans h'⟩
  · apply eventually_nhdsWithin_iff.mp
    apply (eventually_nhds_subtype_iff A x _).mp
    filter_upwards [hw,hi] with y hy h'
    exact congrArg Subtype.val ((congrArg g hy).trans h'.1)
  intro w hw
  exact (hs (w ∘ Subtype.val)).mp ⟨w,hw,EventuallyEq.rfl⟩

end DomainQuotient
end
end ZilberPink.Coordinates
