import ZilberPink.BBTLevelCoverMap
import Mathlib.Topology.Covering.Basic

/-! Branching at a change of level requires a stabilizer acting nontrivially on flags. -/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter Function PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ H : Subgroup (RationalChange r)} (h : Γ ≤ H) (D : Set (polarizedFrames w a Q))

variable (hQ : ∀ e ∈ H, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

variable (hD : Saturated H D) (hI : ∀ e ∈ H, e.integral)

include hQ hD hI in
theorem injOn_reduce_of_stabilizer (B : D)
    (hB : ∀ e ∈ flagStabilizer H B.val, e ∈ Γ ∨ ∀ C : D, ∀ p,
      e.l.mulVec '' step a C.val.val p = step a C.val.val p) :
    ∃ U ∈ 𝓝 (project (Γ:=Γ) B), InjOn (reduce h D) U := by
  obtain ⟨U,hU,W,hW,he⟩ := mem_nhds_prod_iff.mp (eventually_mk_eq_iff_stabilizer hQ hI B.val)
  let L := (Subtype.val : D → _) ⁻¹' (U ∩ W)
  have hL : L ∈ 𝓝 B := (continuous_subtype_val.tendsto B) (inter_mem hU hW)
  have hm := DomainQuotient.isOpenQuotientMap (fun e he => hQ e (h he)) (hD.local_of_le D h)
  refine ⟨project (Γ:=Γ) '' L,hm.isOpenMap.image_mem_nhds hL,?_⟩
  rintro _ ⟨C,hC,rfl⟩ _ ⟨E,hE,rfl⟩ hh
  have ht : (C.val,E.val) ∈ U ×ˢ W := ⟨hC.1,hE.2⟩
  obtain ⟨e,hf⟩ := (he ht).mp (congrArg Subtype.val hh)
  apply Subtype.ext
  apply (mk_eq_iff Γ _ _).mpr
  rcases hB e.val e.property with hg | hg
  · exact ⟨e.val,hg,hf⟩
  exact ⟨1,Γ.one_mem,fun p => (hf p).trans ((hg C p).trans (one_step_image _ _ _).symm)⟩

include hQ hD hI in
theorem injOn_reduce (B : D) (hB : ∀ e ∈ flagStabilizer H B.val, ∀ C : D, ∀ p,
    e.l.mulVec '' step a C.val.val p = step a C.val.val p) :
    ∃ U ∈ 𝓝 (project (Γ:=Γ) B), InjOn (reduce h D) U :=
  injOn_reduce_of_stabilizer h D hQ hD hI B (fun e he => Or.inr (hB e he))

private theorem scalar_step_image {e : RationalChange r} {c : ℂ} (hc : c ≠ 0)
    (he : e.l = c • 1) (B : Mat r) (p : ℤ) : e.l.mulVec '' step a B p = step a B p := by
  have hm (u : Vec r) (hu : u ∈ step a B p) (d : ℂ) : d • u ∈ step a B p := by
    obtain ⟨v,hv,rfl⟩ := hu
    refine ⟨d • v,fun i hi => ?_,Matrix.mulVec_smul _ _ _⟩
    simp only [Pi.smul_apply,hv i hi,smul_zero]
  have hl (u : Vec r) : e.l.mulVec u = c • u := by rw [he,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [hl]
    exact hm v hv c
  intro hu
  exact ⟨c⁻¹ • u,hm u hu c⁻¹,by rw [hl,smul_smul,mul_inv_cancel₀ hc,one_smul]⟩

include hQ hD hI in
theorem injOn_reduce_of_scalar (B : D)
    (hB : ∀ e ∈ flagStabilizer H B.val, e ∈ Γ ∨ ∃ c : ℂ, c ≠ 0 ∧ e.l = c • 1) :
    ∃ U ∈ 𝓝 (project (Γ:=Γ) B), InjOn (reduce h D) U := by
  apply injOn_reduce_of_stabilizer h D hQ hD hI B
  intro e he
  rcases hB e he with he | ⟨c,hc,he⟩
  · exact Or.inl he
  exact Or.inr (fun C p => scalar_step_image hc he C.val.val p)

end
end ZilberPink.Coordinates.DomainQuotient
