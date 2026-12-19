import ZilberPink.CuspEquationsCover

/-! # From polydisk recovery to a coordinate boundary -/

namespace ZilberPink.Coordinates

open ProjectiveModel Filter Set HodgeSum
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U}

theorem ProjectiveModel.exactCrossing_of_charts [IrreducibleSpace X] (hs : M.Smooth)
    (h : ∀ x ∉ U, Nonempty (M.CuspChart U x)) : M.ExactCrossing U := by
  intro x hx
  obtain ⟨A⟩ := h x hx
  obtain ⟨L⟩ := hs.2.exists_local_plot x
  obtain ⟨q,hq,h₀,he⟩ := A.recover L.plot L.center
  let a := fun y : Vec (A.k + A.d) => (left y,right y)
  let b := fun y : Vec A.k × Vec A.d => Fin.append y.1 y.2
  have ha : AnalyticAt ℂ a 0 :=
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.castAdd A.d i)).prod
      (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.natAdd A.k i))
  have hb : AnalyticAt ℂ b 0 := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    induction i using Fin.addCases
    · simp only [Fin.append_left]
      exact analyticAt_pi_iff.mp analyticAt_fst _
    simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp analyticAt_snd _
  have ha₀ : a 0 = 0 := rfl
  have hb₀ : b 0 = 0 := by
    ext j
    induction j using Fin.addCases <;> simp [b,-Fin.natAdd_eq_addNat]
  have hab (u) : a (b u) = u := by simp [a,b,left_append,right_append]
  have ht : Tendsto (L.q ∘ M.chart L.j ∘ M.value) (𝓝 (M.point x)) (𝓝 0) := by
    simpa only [Function.comp_apply,M.value_point,L.origin] using L.germAnalytic_parameters.continuousAt.tendsto
  have hi := (M.eventually_point_iff x _).mp (ht.eventually he)
  let B : M.LocalPlot univ x (A.k+A.d) :=
    { j := L.j
      g := A.g ∘ a
      q := b ∘ q ∘ L.q
      plot := (A.source 0 (by simp)).1 a ha ha₀
      center := by rw [Function.comp_apply,ha₀,A.center]
      lands := .of_forall fun _ => mem_univ _
      analytic := (hb.comp_of_eq hq h₀).comp_of_eq L.analytic L.origin
      origin := by rw [Function.comp_apply,Function.comp_apply,L.origin,h₀,hb₀]
      recovers := (L.recovers.and hi).mono fun y h hy => by
        obtain ⟨hj,hrec⟩ := h.1 hy
        refine ⟨hj,?_⟩
        simp only [Function.comp_apply,hab]
        exact h.2.trans hrec }
  refine ⟨A.k,A.d,B,A.positive,?_⟩
  have ht : ∀ᶠ t in 𝓝 0, ‖a t‖ < 1 := ha.continuousAt.norm.eventually_lt continuousAt_const (by simp [ha₀])
  exact ht.mono fun t ht => (A.source _ ht).2.trans JointCusp.divisor_ne

namespace Variation

theorem CommonBoundary.exactCrossing [IrreducibleSpace X] [IrreducibleSpace U] {V : Variation (M.restrictOpen ho) r}
    (h : V.CommonBoundary) (hs : M.Smooth) : M.ExactCrossing U :=
  exactCrossing_of_charts hs fun x hx => ⟨(h x hx).choose⟩

theorem CommonBoundaryCover.crossing {V : Variation M r} (hc : V.CommonBoundaryCover) : M.HasCrossingCover := by
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc
  exact ⟨B,U,ho,hU,f,hf,hk,hd,(hb.exactCrossing B.smooth).coordinate⟩

theorem CommonBoundary.cover [IrreducibleSpace X] [IrreducibleSpace U] {V : Variation (M.restrictOpen ho) r}
    (h : V.CommonBoundary) (hs : M.Smooth) (hk : M.ClassicallyCompact) : V.CommonBoundaryCover :=
  ⟨⟨X,n,M,hs⟩,U,ho,inferInstance,id,(M.restrictOpen ho).regular_id,hk,Function.surjective_id,h⟩

end Variation
end ZilberPink.Coordinates
