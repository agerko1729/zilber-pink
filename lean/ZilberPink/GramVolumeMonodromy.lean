import ZilberPink.GramVolumeField
import ZilberPink.GramVolumeWords
import ZilberPink.GramVolumeExpansion
import ZilberPink.GramFieldDeck
import ZilberPink.GramLeakMovement

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover
open scoped Matrix ComplexOrder
variable {P : Finset ℂ} {w : punctured P}

/-- The constant is chosen before the covering. The hole is given
in the based path covering of the fixed punctured plane. -/
theorem word_displacement {V : Set (Total w)} (hV : V ∈ 𝓝 (PathCover.point w))
    (S : Finset (FundamentalGroup (punctured P) w)) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] (D : ArithmeticFrame.Deck M G)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.π ⁻¹' {w}) (X : Frame (Fin r)),
        (∀ z ∈ V, H.value (transport M.S.cover x z) = metric X) →
        ∀ (v : List (FundamentalGroup (punctured P) w)) (g : G), (∀ a ∈ v, a ∈ S) →
          (M.S.cover.monodromy v.prod.toPath x).val = (flat D).deck g x.val →
          displacement (ρ g) X ≤ v.length*L*Real.sqrt (r*H.total (flat D).base) := by
  obtain ⟨L,hL,hb⟩ := word_variation hV S
  refine ⟨16*L,by positivity,fun n M _ G _ D r ρ H hi x X hx v g hv hg => ?_⟩
  let C := flat D
  let u := transport M.S.cover x
  have hu : Continuous u := continuous_transport _ _ (isOpen_punctured P)
  have hp (t) : M.π (u t) = t.proj := transport_proj ..
  have h₀ : u (PathCover.point w) = x.val := transport_point ..
  have h₁ : u (deck v.prod (PathCover.point w)) = C.deck g x.val := (transport_deck_point ..).trans hg
  have hm : H.value x.val = metric X := by rw [← h₀];exact hx _ (mem_of_mem_nhds hV)
  have hc (k : Total w → M.Ω) (hk : Continuous k) (hq : ∀ z, M.π (k z) = z.proj) :
      ∀ t ∈ V, H.value (k t) = H.value (k (PathCover.point w)) := by
    obtain ⟨a,ha⟩ := C.transitive (u (PathCover.point w)) (k (PathCover.point w)) ((hp _).trans (hq _).symm)
    have he : C.deck a ∘ u = k := M.S.cover.eq_of_comp_eq ((C.continuous a).comp hu) hk
      (funext fun z => (C.preserves a (u z)).trans ((hp _).trans (hq _).symm)) (PathCover.point w) ha
    intro t ht
    have hr : H.value (u t) = metric X := hx t ht
    rw [← he,comp_apply,comp_apply,H.equivariant,H.equivariant,h₀,hm,hr]
  let A := v.length*L*(8*Real.sqrt (r*H.total C.base))
  have hd (k : Total w → M.Ω) (hk : Continuous k) (hq : ∀ z, M.π (k z) = z.proj)
      (B : Mat r) (hB : B.PosSemidef) :
      |logdet (H.value (k (deck v.prod (PathCover.point w)))+B)-logdet (H.value (k (PathCover.point w))+B)| ≤ A := by
    let f := fun z => logdet (H.value (k z)+B)
    have hf : Bounded Total.proj f (8*Real.sqrt (r*H.total C.base)) :=
      bounded_comp hk hq (bounded_field C H hi hB)
    refine hb f _ (by positivity) hf ?_ v hv
    intro b z hz
    exact congrArg (fun a => logdet (a+B))
      (hc (k ∘ deck b) (hk.comp (continuous_deck b)) (fun t => hq (deck b t)) z hz)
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
  unfold A C
  ring

end
end ZilberPink.GramVolume
