import ZilberPink.FirstMonodromyReturn

/-! Continuation of horizontal maps between two holomorphic systems. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Metric Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {D : Set ℂ} {r : ℕ} {A B : ℂ → Mat r}

private def comparisonChange (U V : Mat r) : Mat r ≃ Mat r :=
  if h : U.det ≠ 0 ∧ V.det ≠ 0 then
    { toFun := fun M => V * M * U⁻¹
      invFun := fun M => V⁻¹ * M * U
      left_inv := by
        intro M
        simp [mul_assoc,V.nonsing_inv_mul_cancel_left _ (isUnit_iff_ne_zero.mpr h.2),U.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.1)]
      right_inv := by
        intro M
        simp [mul_assoc,V.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr h.2),U.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.1)] }
  else Equiv.refl _

def comparisonTable (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) : Table D (Between A B) := by
  choose U h₀ hU using fun x : D => exists_fundamental (ha _ x.property)
  choose V h₁ hV using fun x : D => exists_fundamental (hb _ x.property)
  choose s hs hr using fun x : D => Metric.mem_nhds_iff.mp ((hU x).and (hV x))
  refine ⟨fun x => ball x.val (s x),fun _ => isOpen_ball,fun x => mem_ball_self (hs x),
    fun x t => comparisonChange (U x t) (V x t),fun x M => by simp [comparisonChange,h₀,h₁],?_,?_⟩
  · intro x M z hz
    filter_upwards [isOpen_ball.eventually_mem hz] with t ht
    have he : (fun w => comparisonChange (U x w) (V x w) M) =ᶠ[𝓝 t] connect (U x) (V x) M := by
      filter_upwards [isOpen_ball.eventually_mem ht] with w hw
      simp [comparisonChange,(hr x hw).1.1,(hr x hw).2.1,connect]
    exact horizontal_of_frames M (hr x ht).1.2 (hr x ht).2.2 (hr x ht).1.1 he
  intro x F G hF hG he
  have hh := connected_germ (hU x) (hV x) hF
  rw [he] at hh
  exact hh.trans (connected_germ (hU x) (hV x) hG).symm

theorem Along.comparison {x y : D} {γ : Path x y} {u v : I → Mat r}
    (hu : Along (LinearAt A) γ u) (hv : Along (LinearAt B) γ v) (hd : ∀ s, (u s).det ≠ 0) (M : Mat r) :
    Along (Between A B) γ (fun t => v t * M * (u t)⁻¹) := by
  intro s
  obtain ⟨U,hU,h⟩ := hu s
  obtain ⟨V,hV,h'⟩ := hv s
  have he : (U (γ s).val).det ≠ 0 := by rw [← h.self_of_nhds];exact hd s
  have hc : ContinuousAt (fun z => (U z).det) (γ s).val :=
    continuous_id.matrix_det.continuousAt.comp hU.self_of_nhds.continuousAt
  refine ⟨connect U V M,?_,?_⟩
  · filter_upwards [hU,hV,hc.eventually_ne he] with z hm hn hp
    exact horizontal_of_frames M hm hn hp (Eventually.of_forall fun _ => rfl)
  filter_upwards [h,h'] with t ht hj
  rw [ht,hj,connect]

theorem comparison_transport {x y : D} (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D)
    (γ : Path x y) (L M N : Mat r) (hL : L.det ≠ 0) :
    (comparisonTable ha hb).transport.move γ (N * M * L⁻¹) =
      (linearTable hb).transport.move γ N * M * ((linearTable ha).transport.move γ L)⁻¹ := by
  obtain ⟨u,hu,hu₀,hu₁⟩ := (linearTable ha).transport.continuation γ L
  obtain ⟨v,hv,hv₀,hv₁⟩ := (linearTable hb).transport.continuation γ N
  have he := (comparisonTable ha hb).endpoint (hu.comparison hv (hu.linear_det ha (hu₀.symm ▸ hL)) M)
  simpa only [hu₀,hu₁,hv₀,hv₁] using he

end
end ZilberPink.Fuchsian.Infinitesimal
