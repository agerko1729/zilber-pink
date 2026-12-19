import ZilberPink.AAOImage
import ZilberPink.AAORoots

/-!
# Lifting through separated affine equations

Bounds on all the affine coordinates prevent escape to infinity.
A lower bound on the nearby nonzero values of another polynomial
also holds throughout the fiber, by density on the prime locus.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Filter Set
open scoped Topology

variable {n d : ℕ} {P : Spec n} {j : Fin d ↪ Fin n} {x : Vec d} {M : ℝ}

theorem exists_lift_of_separated (hM : 0 < M) (hx : x ∈ locus (PrimeSpectrum.comap (rename j).toRingHom P))
    (h : ∀ i, ∃ f : Polynomial (Pol d), f ≠ 0 ∧ SeparatedCoeffs f M x ∧
      ∀ y ∈ locus P, (f.map (eval (y ∘ j))).IsRoot (y i)) :
    ∃ y ∈ locus P, y ∘ j = x := by
  let R := (M+1)*(M+1)+1
  have hR : 0 ≤ R := by unfold R; positivity
  have h' (i : Fin n) : ∀ᶠ v in 𝓝 x, ∀ y ∈ locus P, y ∘ j = v → ‖y i‖ ≤ R := by
    obtain ⟨f,hf,he,hh⟩ := h i
    filter_upwards [he.near hM] with v hv y hy hj
    rw [← hj] at hv
    exact (hv.bounds hf (by linarith) (hh y hy)).1
  let K := Metric.closedBall (0 : Vec n) R ∩ locus P
  have hc : Continuous (fun y : Vec n => y ∘ j) := continuous_pi fun i => continuous_apply (j i)
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (AffineZeroSet.locus P).isClosed
  have hh : x ∈ (fun y : Vec n => y ∘ j) '' K := by
    by_contra hn
    have hu := (hk.image hc).isClosed.isOpen_compl.mem_nhds hn
    obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hu (eventually_all.mpr h'))
    obtain ⟨y,hy,hj⟩ := coordinate_image_meets P j U ho x hx' hx
    obtain ⟨hn,hb⟩ := hU hj
    apply hn
    refine ⟨y,⟨?_,hy⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hR).mpr fun i => hb i y hy rfl
  obtain ⟨y,⟨_,hy⟩,he⟩ := hh
  exact ⟨y,hy,he⟩

theorem SeparatedCoeffs.avoids {q : Pol n} {f : Polynomial (Pol d)} {y : Vec n}
    (he : SeparatedCoeffs f M (y ∘ j)) (hf : f ≠ 0) (hM : 0 < M)
    (hh : ∀ y ∈ locus P, (f.map (eval (y ∘ j))).IsRoot (eval y q))
    (hy : y ∈ locus P) (hq : q ∉ P.asIdeal) : eval y q ≠ 0 := by
  intro hn
  let R := (M+1)*(M+1)+1
  have hc : Continuous (fun v : Vec n => v ∘ j) := continuous_pi fun i => continuous_apply (j i)
  have hl : ‖eval y q‖ < R⁻¹ := by rw [hn,norm_zero]; unfold R; positivity
  have h₁ := (hc.continuousAt (x := y)).eventually (he.near hM)
  have h₂ := q.continuous_eval.norm.continuousAt (gt_mem_nhds hl)
  obtain ⟨v,⟨hv,hn⟩,h₁,h₂⟩ := ((frequently_mem_locus_ne P hy hq).and_eventually (h₁.and h₂)).exists
  exact h₂.not_ge ((h₁.bounds hf (by linarith) (hh v hv)).2 hn)

end ZilberPink.PrimeChart
