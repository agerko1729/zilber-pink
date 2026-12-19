import ZilberPink.GramVolumeDual
import ZilberPink.GramVolumeField
import ZilberPink.GramVolumeCost
import ZilberPink.GramFieldDeck

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory Energy.Hermitian GramField GramLeak RiemannCover
open scoped Matrix ComplexOrder
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] (D : ArithmeticFrame.Deck M G)

theorem deck_variation {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) (g : G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          ∀ B : Mat r, B.PosSemidef →
            |logdet (metric X+B)-logdet (((rep ρ) g)ᴴ*metric Y*((rep ρ) g)+B)| ≤
              L*Real.sqrt (r*H.total (flat D).base) := by
  let C := flat D
  let U := C.deck g⁻¹ ⁻¹' W
  have hU : U ∈ 𝓝 (C.deck g y) := by
    apply (C.continuous g⁻¹).continuousAt
    rw [flat_cancel]
    exact hW
  obtain ⟨L,hL,h⟩ := field_variation C hV hU
  refine ⟨L,hL,fun r ρ H hH X Y hx hy => ?_⟩
  have hx' := hx _ (mem_of_mem_nhds hV)
  have hy' := hy _ (mem_of_mem_nhds hW)
  have he (z : M.Ω) (hz : z ∈ U) : H.value z = H.value (C.deck g y) := by
    have he : C.deck g (C.deck g⁻¹ z) = z := by simpa using flat_cancel D g⁻¹ z
    rw [← he,H.equivariant,H.equivariant g y,hy _ hz,hy']
  intro B hB
  have ha := h r (rep ρ) H hH (fun z hz => (hx z hz).trans hx'.symm) he B hB
  rwa [hx',H.equivariant g y,hy'] at ha

theorem translate_bound {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) (g : G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          leak ((ρ g)⁻¹.permMatrix ℂ) X Y ≤ r*Real.log 2/2 + L*Real.sqrt (r*H.total (flat D).base) := by
  obtain ⟨L,hL,h⟩ := deck_variation D hV hW g
  refine ⟨L,hL,fun r ρ H hH X Y hx hy => ?_⟩
  have ha := (abs_le.mp (h r ρ H hH X Y hx hy (metric X) (metric_pos X).posSemidef)).1
  have hb : logdet (metric X+metric X) - logdet (metric X) = r*Real.log 2/2 := by
    have hh := leak_metric X X 1
    simpa only [Matrix.conjTranspose_one,one_mul,mul_one,leak,relative_one,identity_cost,Fintype.card_fin] using hh.symm
  change leak ((rep ρ) g) X Y ≤ _
  rw [leak_metric]
  linarith only [ha,hb]

/-- Summing translates gives a bound with the square root of
energy per dimension after normalization. -/
theorem orbit_cost [Fintype G] {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          ∑ g, leak ((ρ g)⁻¹.permMatrix ℂ) X Y ≤ Fintype.card G*(r*Real.log 2/2) + L*Real.sqrt (r*H.total (flat D).base) := by
  choose L hL hb using translate_bound D hV hW
  refine ⟨∑ g, L g,Finset.sum_nonneg fun g _ => hL g,fun r ρ H hH X Y hx hy => ?_⟩
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun g _ => hb g r ρ H hH X Y hx hy)

end
end ZilberPink.GramVolume
