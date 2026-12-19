import ZilberPink.AAVNewton

/-!
# A single normalized system for the sheet and the graph

Correct the coordinate map by the difference between the
graph residual and its linear prediction. The first derivative
of the correction vanishes at the center.
-/

namespace ZilberPink.Precision

open Filter
open scoped Topology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

private theorem system_diff {f : E → E} {φ : E → H} {w : E} (hf : DifferentiableAt ℂ f w)
    (hφ : DifferentiableAt ℂ φ w) (B : H →L[ℂ] E) (D : E →L[ℂ] H) :
    let G := fun w => f w + B (φ w - D (f w))
    let e := fderiv ℂ f w - ContinuousLinearMap.id ℂ E
    DifferentiableAt ℂ G w ∧ fderiv ℂ G w - ContinuousLinearMap.id ℂ E =
      e + B.comp ((fderiv ℂ φ w - D) - D.comp e) := by
  have ht := hf.hasFDerivAt.add (B.hasFDerivAt.comp w (hφ.hasFDerivAt.sub (D.hasFDerivAt.comp w hf.hasFDerivAt)))
  refine ⟨ht.differentiableAt,?_⟩
  have hd : fderiv ℂ (fun w => f w + B (φ w - D (f w))) w =
      fderiv ℂ f w + B.comp (fderiv ℂ φ w - D.comp (fderiv ℂ f w)) := ht.fderiv
  rw [hd]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,map_sub]
  abel

theorem exists_implicit_zero [CompleteSpace E] {x : ℕ → E} {f : ℕ → E → E} {φ : ℕ → E → H}
    {B : ℕ → H →L[ℂ] E} {D : ℕ → E →L[ℂ] H} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hB : ModerateNorm l u g B) (hD : ModerateNorm l u g D)
    (h₀ : ∀ᶠ a in l, f a (x a) = 0) (he : NegligibleNorm l u g (fun a => φ a (x a)))
    (h : ∀ w : ℕ → E, NegligibleNorm l u g (fun a => x a - w a) →
      (∀ᶠ a in l, DifferentiableAt ℂ (f a) (w a) ∧ DifferentiableAt ℂ (φ a) (w a)) ∧
      NegligibleNorm l u g (fun a => fderiv ℂ (f a) (w a) - ContinuousLinearMap.id ℂ E) ∧
      NegligibleNorm l u g (fun a => fderiv ℂ (φ a) (w a) - D a)) :
    ∃ y : ℕ → E, NegligibleNorm l u g (fun a => x a - y a) ∧ ∀ᶠ a in l,
      f a (y a) + B a (φ a (y a) - D a (f a (y a))) = 0 ∧ ‖x a - y a‖ ≤ 4 * ‖B a (φ a (x a))‖ := by
  let G := fun a w => f a w + B a (φ a w - D a (f a w))
  have hz : (fun a => B a (φ a (x a))) =ᶠ[l] fun a => G a (x a) :=
    h₀.mono fun a ha => by simp [G,ha]
  have hG := (hB.apply_small hu he).congr hz
  obtain ⟨y,hy,hh⟩ := exists_negligible_zero (F := G) hu hG (by
    intro w hw
    obtain ⟨ht,hf,hp⟩ := h w hw
    have hs := hf.add hu (hB.comp_small hu (hp.sub hu (hD.comp_small hu hf)))
    have hb := (hs.tendsto_zero hu).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [ht,hb] with a ha hb
    obtain ⟨hd,he⟩ := system_diff ha.1 ha.2 (B a) (D a)
    refine ⟨hd,?_⟩
    unfold G
    rw [he]
    exact (mem_ball_zero_iff.mp hb).le)
  refine ⟨y,hy,?_⟩
  filter_upwards [hh,h₀] with a hh ha
  simpa only [G,ha,map_zero,sub_zero,zero_add] using hh

end ZilberPink.Precision
