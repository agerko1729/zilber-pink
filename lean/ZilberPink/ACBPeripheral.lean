import ZilberPink.ACBLift
import ZilberPink.ACBExtension

/-!
# Finite peripheral monodromy

After a finite power substitution the horizontal
filtration in a flat lattice marking extends with
polarized limit. The original map to the base need
not extend. The conclusion compares with actual
transport to any prescribed accessible reference.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PuncturedLine Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) {p : ℂ} {r R : ℝ} {f : ℂ → X} {m : ℕ} {x y : X}

theorem FlatAt.transport {V : Variation M d} {A : ℂ → RationalChange d} {t : ℂ}
    (h : V.FlatAt x f A t) (γ : Path (M.point x) (M.point y)) :
    V.FlatAt y f (fun z => V.transportChange γ * A z) t := by
  obtain ⟨⟨δ,hδ⟩,hl⟩ := h
  refine ⟨⟨δ.trans γ,by rw [transportChange_trans_mul,hδ]⟩,?_⟩
  filter_upwards [hl] with z hz
  obtain ⟨hu,he⟩ := hz
  exact ⟨hu, by rw [he,mul_assoc]⟩

theorem holomorphicDisk_extension (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (_hm : 0 < m)
    (hm : (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l ^ m = 1)
    (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    let g := f ∘ powerDisk p r m
    ∃ (A : ℂ → RationalChange d) (F : ℂ → Mat d),
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → V.FlatAt x g A z) ∧
      AnalyticAt ℂ F 0 ∧ Polarized V.weight V.label (V.Q x) (F 0) ∧
      HorizontalFrame V.label (Function.update (V.flatFrame g A) 0 (F 0) ∘ center 0) (F ∘ center 0) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (F z).det ≠ 0 ∧ ∀ q, step V.label (F z) q = step V.label (V.flatFrame g A z) q := by
  obtain ⟨A,hA⟩ := V.exists_power_marking hf hr hr' hm
  let B := fun z => V.transportChange γ * A z
  let g := f ∘ powerDisk p r m
  have hB (z : ℂ) (hn : z ≠ 0) (hz : ‖z‖ < 1) : V.FlatAt x g B z := (hA z hn hz).2.transport γ
  have hd : HorizontalDisk V.weight V.label (V.Q x) (V.flatFrame g B) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with z hn hz
    have hu : ‖z‖ < 1 := by simpa using hz
    exact V.horizontalAt_of_flatAt (hB z hn hu) (hA z hn hu).1
  obtain ⟨F,hF⟩ := hd.extension
  exact ⟨B,F,hB,hF⟩

end ZilberPink.Coordinates.Variation
