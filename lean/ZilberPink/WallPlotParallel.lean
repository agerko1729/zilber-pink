import ZilberPink.WallPlotSource

/-!
# Joint parallel marking in simply connected coordinates

Deck actions are isometric integral matrices in the marking at the base point.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set WeightEstimate
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {W : Set E} [SimplyConnectedSpace W] [LocPathConnectedSpace W] {f : E → X}

theorem exists_parallel_source (ho : IsOpen W) (hf : ∀ x ∈ W, M.AnalyticSource f x) (b : W) :
    ∃ H : E → Mat r, (∀ x ∈ W, MarkedSource V.weight V.label (V.Q (f b)) H x ∧
      ∃ γ : Path (M.point (f x)) (M.point (f b)), (V.transportedFrame γ).val = H x) ∧
      ∀ D : C(W,W), (∀ x : W, f (D x) = f x) → ∃ T : RationalChange r, T.integral ∧
        (∀ v u, pairing (V.Q (f b)) (T.l.mulVec v) (T.l.mulVec u) = pairing (V.Q (f b)) v u) ∧
          ∀ x : W, H (D x) = T.l * H x := by
  classical
  let F : C(W,M.Points) := ⟨fun x => M.point (f x),
    continuous_iff_continuousAt.mpr fun x => (ProjectiveModel.AnalyticSource.continuousAt (hf x x.property)).comp continuous_subtype_val.continuousAt⟩
  let A (x : E) := if hx : x ∈ W then V.parallelMark F b ⟨x,hx⟩ else 1
  have ha (x : W) : A x = V.parallelMark F b x := dif_pos x.2
  let H := fun x => (A x).l * V.H (f x) (f x)
  refine ⟨H,?_,?_⟩
  · intro x hx
    let a : W := ⟨x,hx⟩
    let γ : Path (M.point (f x)) (M.point (f b)) := (PathConnectedSpace.somePath a b).map F.continuous
    have hγ : V.transportChange γ = A x := (ha a).symm
    have he : (V.transportedFrame γ).val = H x := congrArg (fun e : RationalChange r => e.l * V.H (f x) (f x)) hγ
    have ht : ∀ᶠ y in 𝓝 x, ∃ h : f y ∈ V.patch (f x), A y = A x * V.transition h (V.covers (f y)) := by
      rw [← ho.nhdsWithin_eq hx,← eventually_nhds_subtype_iff W a]
      filter_upwards [V.parallelMark_near F b a] with y hy
      obtain ⟨hy,he⟩ := hy
      exact ⟨hy,(ha y).trans (he.trans (congrArg (· * _) (ha a).symm))⟩
    refine ⟨⟨he ▸ V.polarized_in_marking γ (V.covers (f x)),?_⟩,γ,he⟩
    intro d q hq h₀
    have hplot : M.Plot (fun s => (f ∘ q) (0+s)) := by simpa only [zero_add] using hf x hx q hq h₀
    have ht' : Tendsto q (𝓝 0) (𝓝 x) := h₀ ▸ hq.continuousAt.tendsto
    subst x
    have hp := V.markedAt_of_local_transport (A ∘ q) (f := f ∘ q) (t := 0) hplot γ hγ (ht'.eventually ht)
    simpa only [Function.comp_def,zero_add,H] using hp.2
  intro D hD
  let γ := (PathConnectedSpace.somePath (D b) b).map F.continuous
  let T := V.parallelMark F b (D b)
  refine ⟨T,V.transportChange_integral γ,?_,?_⟩
  · intro v u
    have h := V.transportChange_isometry γ v u
    change pairing (V.Q (f b)) (T.l.mulVec v) (T.l.mulVec u) = pairing (V.Q (f (D b))) v u at h
    rwa [hD] at h
  intro x
  have he := V.parallelMark_symmetry F b D (fun u => congrArg M.point (hD u)) x
  unfold H
  rw [ha,ha,hD,he,RationalChange.mul_l,mul_assoc]

end ZilberPink.Coordinates.Variation
