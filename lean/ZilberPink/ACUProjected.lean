import ZilberPink.ACURegular
import ZilberPink.ACUInverse
import ZilberPink.PeriodStabilizerCount

/-!
# Immersed flags on a stabilizer stratum

When the order of the central stabilizer is minimal along a
flag plot, the local inverse functions of an immersion descend
to the quotient. The conclusion concerns the individual image
germ and permits nontrivial stabilizers.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Filter Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {b : Vec d → DomainQuotient Γ D}

theorem EmbeddingChart.regularImageGerm_of_inverse (L : EmbeddingChart (b 0) k)
    (ha : AnalyticAt ℂ (L.coord ∘ b) 0) {g : Vec k → Vec d}
    (hg : AnalyticAt ℂ g (L.coord (b 0))) (he : ∀ᶠ t in 𝓝 0, g (L.coord (b t)) = t) :
    RegularImageGerm (b 0) (map b (𝓝 0)) d := by
  let S := {y | L.coord (b (g y)) = y}
  have hm : ∀ᶠ t in 𝓝 0, L.coord (b t) ∈ S := he.mono fun _ h => congrArg (L.coord ∘ b) h
  refine ⟨k,L,S,?_,L.coord ∘ b,g,ha,hg,rfl,hm.and he,.of_forall fun _ h => h⟩
  rw [map_map]
  refine le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto,hm⟩) ?_
  intro U hU
  have ht : Tendsto g (𝓝 (L.coord (b 0))) (𝓝 0) := by
    simpa only [he.self_of_nhds] using hg.continuousAt.tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually hU),self_mem_nhdsWithin] with y hy hs
  change L.coord (b (g y)) ∈ U at hy
  rwa [hs] at hy

theorem EmbeddingChart.regularImageGerm_of_flags (L : EmbeddingChart (b 0) k)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hD : LocallySaturated Γ D)
    {B : Vec d → Mat r} (ha : AnalyticAt ℂ B 0) (hr : flagRank a B = d)
    (hm : ∀ᶠ t in 𝓝 0, ∃ C : D, C.val.val = B t ∧ project C = b t)
    (hc : ∀ᶠ t in 𝓝 0, stabilizerCount (b 0).val ≤ stabilizerCount (b t).val) :
    RegularImageGerm (b 0) (map b (𝓝 0)) d := by
  classical
  obtain ⟨C,hC,h₀⟩ := hm.self_of_nhds
  let E : Vec d → D := fun t => if h : ∃ C : D, C.val.val = B t ∧ project C = b t then h.choose else C
  have he : ∀ᶠ t in 𝓝 0, (E t).val.val = B t ∧ project (E t) = b t := by
    filter_upwards [hm] with t ht
    simp only [E,dif_pos ht]
    exact ht.choose_spec
  have ht : Tendsto E (𝓝 0) (𝓝 C) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    rw [hC]
    exact (tendsto_congr' (he.mono fun _ h => h.1)).mpr ha.continuousAt.tendsto
  have hb : Tendsto b (𝓝 0) (𝓝 (b 0)) := by
    rw [← h₀]
    exact (((isOpenQuotientMap hQ hD).continuous.tendsto C).comp ht).congr' (he.mono fun _ h => h.2)
  have hL : AnalyticAt ℂ (L.coord ∘ b) 0 := by
    have hu : Holomorphic univ (project C) L.coord := h₀.symm ▸ L.holomorphic _ L.mem
    obtain ⟨F,hF,hF'⟩ := (holomorphic_at_project hQ hD univ C L.coord).mp hu
    apply (hF.comp_of_eq ha hC.symm).congr
    filter_upwards [ht.eventually hF',he] with t ht he
    simpa only [he.1,he.2,Function.comp_apply] using ht (mem_univ _)
  let A := {y : PolarizedQuotient w a Q Γ | stabilizerCount (b 0).val ≤ stabilizerCount y}
  have hsep : LocallySeparated A C.val := locallySeparated_of_min hQ hI (.of_forall fun _ h => by
    change stabilizerCount (project (Γ := Γ) C).val ≤ _
    rw [h₀]
    exact h)
  obtain ⟨U,ho,hu,hs⟩ := hsep.exists_open
  obtain ⟨g,hg,hg',W,hW,hw⟩ := LowerGauge.exists_flag_inverse ha (hC ▸ C.val.property.1) hr
  let T := U ∩ W
  have hT : T ∈ 𝓝 C.val.val := inter_mem (ho.mem_nhds hu) (hC.symm ▸ hW)
  let v : DomainQuotient Γ D → Vec d := fun y =>
    if h : ∃ F : D, F.val.val ∈ T ∧ project F = y then g h.choose.val.val else 0
  have hv : ∀ᶠ F in 𝓝 C, project (Γ := Γ) F ∈ Subtype.val ⁻¹' A → g F.val.val = v (project F) := by
    filter_upwards [((continuous_subtype_val.comp continuous_subtype_val).tendsto C).eventually hT] with F hF hA
    have hl : ∃ G : D, G.val.val ∈ T ∧ project (Γ := Γ) G = project F := ⟨F,hF,rfl⟩
    simp only [v,dif_pos hl]
    exact hw _ hF.2 _ hl.choose_spec.1.2
      (hs _ _ hF.1 hl.choose_spec.1.1 hA (congrArg Subtype.val hl.choose_spec.2.symm))
  have hhol : Holomorphic (Subtype.val ⁻¹' A) (b 0) v := ⟨C,h₀,g,hC.symm ▸ hg,hv⟩
  choose F hF hF' using fun i => L.factors _ L.mem _ _ (hhol.component i)
  apply L.regularImageGerm_of_inverse hL (analyticAt_pi_iff.mpr hF)
  filter_upwards [hb.eventually (eventually_all.mpr hF'),ht.eventually hv,he,hg',hc] with t h₁ h₂ h₃ h₄ h₅
  rw [h₃.1,h₃.2,h₄] at h₂
  exact (funext fun i => h₁ i h₅).trans (h₂ h₅).symm

end ZilberPink.Coordinates.DomainQuotient
