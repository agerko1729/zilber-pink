import ZilberPink.GramVolumeMonodromy
import ZilberPink.GramVolumeShortWord
import ZilberPink.GramVolumeBridge

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover
variable {P : Finset ℂ} {w : punctured P}

/-- A based hole held fixed on the path cover permits the
arithmetic cover to vary. The loss is linear in its degree. -/
theorem degree_displacement {V : Set (Total w)} (hV : V ∈ 𝓝 (PathCover.point w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        (∀ z ∈ V, H.value (transport M.S.cover x z) = metric X) → ∀ g : G,
          displacement (ρ g) X ≤ M.S.degree*L*Real.sqrt (r*H.total (flat D).base) := by
  classical
  obtain ⟨S,hf,hS⟩ := Coordinates.AffineLine.finite_alphabet P w
  obtain ⟨L,hL,h⟩ := word_displacement hV hf.toFinset
  refine ⟨L,hL,fun n M _ G _ D r ρ H hi x X hx g => ?_⟩
  let y : M.layer w := ⟨(flat D).deck g x.val,((flat D).preserves g x.val).trans x.property⟩
  obtain ⟨v,hv,hl,he⟩ := short_word M S hS x y
  have ha := h n M G D r ρ H hi x X hx v g (fun a ha => hf.mem_toFinset.mpr (hv a ha)) (congrArg Subtype.val he)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le) hL

theorem degree_overhead {V : Set (Total w)} (hV : V ∈ 𝓝 (PathCover.point w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Fintype G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        (∀ z ∈ V, H.value (transport M.S.cover x z) = metric X) →
          overhead ρ X X ≤ (1+M.S.degree)*r*Real.log 2/2 + (M.S.degree:ℝ)^2*L*Real.sqrt (r*H.total (flat D).base) := by
  obtain ⟨L,hL,h⟩ := degree_displacement hV
  refine ⟨L,hL,fun n M _ G _ _ D r ρ H hi x X hx => ?_⟩
  have hb (g : G) : leak ((ρ g)⁻¹.permMatrix ℂ) X X ≤
      M.S.degree*L*Real.sqrt (r*H.total (flat D).base) + r*Real.log 2/2 := by
    have he := h n M G D r ρ H hi x X hx g
    have hs := logVol_le_positive (relative ((ρ g)⁻¹.permMatrix ℂ) X X)
    rw [Fintype.card_fin] at hs
    unfold displacement at he
    unfold leak
    linarith only [he,hs,positive_nonneg (relative ((ρ g).permMatrix ℂ) X X)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun g _ => hb g
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,card_group M D x.val] at ht
  unfold overhead
  rw [Fintype.card_fin]
  linarith only [ht]

end
end ZilberPink.GramVolume
