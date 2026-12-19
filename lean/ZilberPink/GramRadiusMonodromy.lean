import ZilberPink.GramRadiusField
import ZilberPink.GramRadiusWords
import ZilberPink.GramVolumeMonodromy

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover
open scoped Matrix ComplexOrder
variable {P : Finset ℂ} {w : punctured P} {D₀ : Disk}

theorem word_potential (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val)
    (S : Finset (FundamentalGroup (punctured P) w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base →
        ∀ (j : ℕ) (c : ℝ), Control H D₀ j c →
        ∀ (v : List (FundamentalGroup (punctured P) w)), (∀ a ∈ v, a ∈ S) →
        ∀ (k : Total w → M.Ω), Continuous k → (∀ z, M.π (k z) = z.proj) →
        ∀ (B : Mat r), B.PosSemidef →
          |logdet (H.value (k (deck v.prod (PathCover.point w)))+B)-logdet (H.value (k (PathCover.point w))+B)| ≤
            (v.length*L+128*Real.sqrt (j+1))*Real.sqrt (r*H.total (flat D).base)+2*c := by
  obtain ⟨T,rfl,hT⟩ := exists_centered hD hw
  obtain ⟨L,hL,hb⟩ := word_bound T S
  refine ⟨8*L,by positivity,fun n M _ G _ D r ρ H hi j c hc v hv k hk hq B hB => ?_⟩
  let C := flat D
  let R := 64*Real.sqrt ((j+1)*(r*H.total C.base))+c
  let A := v.length*L*(8*Real.sqrt (r*H.total C.base))+2*R
  have he : A = (v.length*(8*L)+128*Real.sqrt (j+1))*Real.sqrt (r*H.total (flat D).base)+2*c := by
    unfold A R C
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ j+1)]
    ring
  rw [← he]
  let f := fun z => logdet (H.value (k z)+B)
  have hf : Bounded Total.proj f (8*Real.sqrt (r*H.total C.base)) :=
    bounded_comp hk hq (bounded_field C H hi hB)
  refine hb f _ R (by positivity) hf ?_ v hv
  intro b
  let F : DiskLift C.proj T.disk := ⟨k ∘ deck b ∘ T.chart.lift,hk.comp ((continuous_deck b).comp T.chart.cont),
    fun z hz => (congrArg Subtype.val (hq _)).trans (T.chart.proj z hz)⟩
  have hr := mean_control H F hi hc hB
  change |T.mean (f ∘ deck b) - f (deck b (T.chart.lift T.disk.center))| ≤ R at hr
  rwa [hT] at hr

/-- All comparison constants except the displayed center error
are independent of the depth and the covering. -/
theorem word_displacement (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val)
    (S : Finset (FundamentalGroup (punctured P) w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.π ⁻¹' {w}) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), Control H D₀ j c →
        ∀ (v : List (FundamentalGroup (punctured P) w)) (g : G), (∀ a ∈ v, a ∈ S) →
          (M.S.cover.monodromy v.prod.toPath x).val = (flat D).deck g x.val →
          displacement (ρ g) X ≤ (v.length*L+256*Real.sqrt (j+1))*Real.sqrt (r*H.total (flat D).base)+4*c := by
  obtain ⟨L,hL,hb⟩ := word_potential hD hw S
  refine ⟨2*L,by positivity,fun n M _ G _ D r ρ H hi x X hm j c hc v g hv hg => ?_⟩
  let C := flat D
  let u := transport M.S.cover x
  have hu : Continuous u := continuous_transport _ _ (isOpen_punctured P)
  have hp (t) : M.π (u t) = t.proj := transport_proj ..
  have h₀ : u (PathCover.point w) = x.val := transport_point ..
  have h₁ : u (deck v.prod (PathCover.point w)) = C.deck g x.val := (transport_deck_point ..).trans hg
  let A := (v.length*L+128*Real.sqrt (j+1))*Real.sqrt (r*H.total (flat D).base)+2*c
  have hd := hb n M G D r ρ H hi j c hc v hv
  have he (a : G) : (((rep ρ) a)ᴴ*metric X*((rep ρ) a)).PosDef := by
    rw [← hm,← H.equivariant]
    exact H.pos _
  have hφ : positive (relative ((ρ g)⁻¹.permMatrix ℂ) X X) ≤ A := by
    refine expansion X X (he g) fun B hB => ?_
    have hh := (abs_le.mp (hd u hu hp B hB)).2
    rwa [h₀,h₁,H.equivariant,hm] at hh
  have hψ : positive (relative ((ρ (g⁻¹))⁻¹.permMatrix ℂ) X X) ≤ A := by
    refine expansion X X (he g⁻¹) fun B hB => ?_
    have hh := hd (C.deck g⁻¹ ∘ u) ((C.continuous g⁻¹).comp hu)
      (fun z => (C.preserves g⁻¹ (u z)).trans (hp z)) B hB
    rw [comp_apply,comp_apply,h₀,h₁,flat_cancel,H.equivariant,hm,abs_sub_comm] at hh
    exact (abs_le.mp hh).2
  rw [map_inv,inv_inv] at hψ
  unfold displacement
  refine (add_le_add hφ hψ).trans_eq ?_
  unfold A
  ring

end
end ZilberPink.GramRadius
