import ZilberPink.FMFrame
import ZilberPink.HorizontalRank
import ZilberPink.CompactCurve

/-!
# Persistence of a maximizing Hodge vector in a local marking
-/

namespace ZilberPink.Coordinates

open Set Filter FiniteMonodromy LowerGauge
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {a : Fin r → ℤ} {H F : Vec d → Mat r}

private theorem lowering_frame (h : HorizontalFrame a H F) (hd : (H 0).det ≠ 0) :
    ∃ G : Vec d → Mat r, HorizontalFrame a H G ∧ G 0 = H 0 ∧
      ∀ᶠ t in 𝓝 0, ∃ R : Mat r, G t = H 0 * R ∧ ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j := by
  obtain ⟨B, h₀, hb, _⟩ := h.normalized hd
  have hB : AnalyticAt ℂ B 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hb.analytic i)
  let R := sliceCoordinates a (H 0) ∘ B
  let G := fun t => H 0 * R t
  have hR : AnalyticAt ℂ R 0 := (analytic_sliceCoordinates a hd).comp_of_eq hB h₀
  have ht : Tendsto B (𝓝 0) (𝓝 (H 0)) := by simpa only [h₀] using hB.continuousAt.tendsto
  have he := ht.eventually (eventually_sliceCoordinates a hd)
  refine ⟨G, h.change_frame ?_ ?_, ?_, he.mono fun t hh => ⟨R t, rfl, hh.2.1⟩⟩
  · exact analytic_mul_frame (A := fun _ => H 0) (fun _ _ => analyticAt_const)
      (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hR i))
  · filter_upwards [he, hb.flags] with t hh hk
    exact ⟨by rw [show G t = _ * _ from rfl, Matrix.det_mul]; exact mul_ne_zero hd hh.1,
      fun p => (hh.2.2 p).trans (hk.2 p)⟩
  simp only [G, R, Function.comp_apply, h₀, sliceCoordinates_self a hd, mul_one]

private theorem multiply_frame (h : HorizontalFrame a H F) {A : Mat r} (hA : A.det ≠ 0) :
    HorizontalFrame a (fun t => A * H t) (fun t => A * F t) :=
  h.of_change A hA (Eventually.of_forall fun _ _ => (columnSpace_mul ..).symm)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X} {p : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem near_maximizing_vector (hs : M.Smooth) {A : Mat r} (hA : A.det ≠ 0)
    (hf : M.Near x fun y => Polarized V.weight V.label Q (A * V.H x y) ∧
      ∀ q, p < q → piece V.label (A * V.H x y) q ⊆ piece V.label (A * V.H x x) q)
    {L : Vec r →L[ℂ] ℂ} {m : ℝ} (hm : 0 < m)
    (hu : M.Near x fun y => ∀ v ∈ piece V.label (A * V.H x y) p,
      ‖L v‖ ^ 2 ≤ m * energy V.weight p Q v)
    {v : Vec r} (hv : v ∈ piece V.label (A * V.H x x) p) (heq : ‖L v‖ ^ 2 = m * energy V.weight p Q v) :
    M.Near x (fun y => v ∈ piece V.label (A * V.H x y) p) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hi : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  obtain ⟨F, hF⟩ := V.transversality x _ P.g P.plot (P.plot.eventually_of_near (V.openPatch _ _ hi))
  obtain ⟨G, hG, h₀, hl⟩ := lowering_frame hF (V.polarized _ _ hi).basis
  let H := fun t => A * V.H x (P.g t)
  let B := fun t => A * G t
  have hH₀ : H 0 = A * V.H x x := by simp only [H, P.center]
  have hB : HorizontalFrame V.label H B := multiply_frame hG hA
  have hB₀ : B 0 = H 0 := congrArg (A * ·) h₀
  have ht : ∀ᶠ t in 𝓝 0, HorizontalFrame V.label (fun u => H (t + u)) (fun u => B (t + u)) :=
    (V.eventually_horizontalFrame P.plot hi hG).mono fun _ h => multiply_frame h hA
  have hl' : ∀ᶠ t in 𝓝 0, ∃ R : Mat r, B t = H 0 * R ∧
      ∀ i j, V.label j ≤ V.label i → R i j = (1 : Mat r) i j := by
    filter_upwards [hl] with t h
    obtain ⟨R, hr, he⟩ := h
    exact ⟨R, (congrArg (A * ·) hr).trans (mul_assoc ..).symm, he⟩
  have pull {P' : X → Prop} (h : M.Near x P') : ∀ᶠ t in 𝓝 0, P' (P.g t) :=
    P.plot.eventually_of_near (P.center.symm ▸ h)
  have hp : ∀ᶠ t in 𝓝 0, Polarized V.weight V.label Q (H t) ∧
      ∀ q, p < q → piece V.label (H t) q ⊆ piece V.label (H 0) q := by
    rw [hH₀]
    exact pull hf
  have hm' : ∀ᶠ t in 𝓝 0, ∀ v ∈ piece V.label (H t) p, ‖L v‖ ^ 2 ≤ m * energy V.weight p Q v := by
    exact pull hu
  apply P.near_of_eventually
  exact frame_stationary hB hB₀ ht hl' hp hm hm' (hH₀.symm ▸ hv) heq

end Variation
end ZilberPink.Coordinates
