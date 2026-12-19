import ZilberPink.ZVConfiguration
import ZilberPink.ZVMoveCover
import ZilberPink.ZVLocal

/-!
# Local variation on a punctured plane

We keep the original covering and its representation,
moving its projection by smooth translations at the ends.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Function Hermitian
open scoped Topology

variable {I F Ω : Type*} [Fintype I] [Group F] [TopologicalSpace Ω]
  {q : I → ℂ} {X : FlatCover F Ω} {r : ℕ} {ρ : F →* Mat r}

theorem wholeEnergy_center {e : ℂ ≃ₜ ℂ} (he : (e : ℂ → ℂ) = id)
    (hne : (wholeValues X ρ).Nonempty) : wholeEnergy (moveCover X e) ρ = wholeEnergy X ρ := by
  have he' : e = Homeomorph.refl ℂ := DFunLike.coe_injective he
  subst e
  let φ := moveMarking X (Homeomorph.refl ℂ) contDiff_id contDiff_id
  have h : φ.forward.Bounded 1 := by
    simpa only [mul_zero,add_zero] using φ.bounded_of_near (δ := 0) (by norm_num) (fun z _ => by
      change ‖fderiv ℝ id z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 0
      rw [fderiv_id,sub_self,norm_zero])
  obtain ⟨_,hl,hu⟩ := φ.compare zero_lt_one h hne
  exact le_antisymm (by simpa only [one_mul] using hu) (by simpa only [one_mul] using hl)

theorem MotionBumps.lipschitz_infimum (B : MotionBumps q) (hx : X.base = (range q)ᶜ)
    (hne : (wholeValues X ρ).Nonempty) :
    ∃ (e : (I → ℂ) → ℂ ≃ₜ ℂ) (S : Set (I → ℂ)), S ∈ 𝓝 q ∧
      (∀ t ∈ S, (e t : ℂ → ℂ) = B.motion t ∧ ContDiff ℝ 1 ((e t).symm : ℂ → ℂ) ∧
        (moveCover X (e t)).base = (range t)ᶜ ∧ (wholeValues (moveCover X (e t)) ρ).Nonempty) ∧
      let E := fun t => wholeEnergy (moveCover X (e t)) ρ
      E q = wholeEnergy X ρ ∧
      (wholeEnergy X ρ = 0 → ∀ t ∈ S, E t = 0) ∧
      ∃ L : NNReal, LipschitzOnWith (36*‖wholeEnergy X ρ‖₊*L) E S ∧
        (0 < wholeEnergy X ρ → (∀ t ∈ S, 0 < E t) ∧ LipschitzOnWith (18*L) (Real.log ∘ E) S) := by
  obtain ⟨e,he⟩ := B.exists_smooth_motions
  let Y := fun t => moveCover X (e t)
  have hm : ∀ᶠ t in 𝓝 q, ∃ φ : MarkedMotion X (Y t), EqOn φ.forward.base (B.motion t) X.base := by
    filter_upwards [he] with t ht
    have hd : ContDiff ℝ 1 (e t : ℂ → ℂ) := ht.1.symm ▸ B.smooth_plane t
    exact ⟨moveMarking X (e t) hd ht.2, fun z _ => congrFun ht.1 z⟩
  obtain ⟨U,hU,L,hne',hLip,hlog⟩ := locally_lipschitz_of_smooth_motion hne B.compact_disks
    (fun _ _ => B.smooth.contDiffAt) (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center hm
  let S := U ∩ {t | (e t : ℂ → ℂ) = B.motion t ∧ ContDiff ℝ 1 ((e t).symm : ℂ → ℂ)}
  have hS : S ∈ 𝓝 q := inter_mem hU he
  have hq := wholeEnergy_center (he.self_of_nhds.1.trans B.at_center) hne
  refine ⟨e,S,hS,?_,hq,?_,L,hLip.mono inter_subset_left,?_⟩
  · exact fun t ht => ⟨ht.2.1,ht.2.2,moveCover_punctures X (e t) hx (fun i => by
      rw [ht.2.1,B.moves]),hne' t ht.1⟩
  · intro hz t ht
    have hd := hLip.dist_le_mul t ht.1 q (mem_of_mem_nhds hU)
    simp only [hz,nnnorm_zero,mul_zero,zero_mul,NNReal.coe_zero] at hd
    exact (dist_le_zero.mp hd).trans (hq.trans hz)
  · intro hp
    exact ⟨fun t ht => (hlog hp).1 t ht.1,(hlog hp).2.mono inter_subset_left⟩

end ZilberPink.Energy.Cut
