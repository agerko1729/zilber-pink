import ZilberPink.ADDAgreement
import ZilberPink.ADDUniform
import ZilberPink.ADDBranch

/-!
# Two applications of comparison in an integral presentation

With two independently varying parameters, coincident
nonconstant period germs agree. Comparison with the same
branch at identical parameters controls stabilizers.
-/

namespace ZilberPink.Coordinates.LogPair.Branch

open Filter Set PeriodEnds HodgeMinors DomainQuotient PolarizedQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {f g : ℂ → X} {x : X} {Γ : Subgroup (RationalChange d)}
    (A : Branch V x f) (B : Branch V x g) (hs : M.Smooth) (hΓ : V.monodromyGroup x ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q x) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q x) v u)
    (hI : ∀ e ∈ Γ, e.integral)
    {I : Type} {l : Filter I} {t v : I → ℂ}

include hQ hI in
theorem agreement (h : Rigid A.D B.D) (ht : Tendsto t l (𝓝[≠] 0)) (hv : Tendsto v l (𝓝[≠] 0)) :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    let q' := V.hodgePeriodMap hΓ hs ∘ M.point ∘ g
    ∀ᶠ i in l, q (t i) = q' (v i) → Varies q (t i) → Varies q' (v i) →
      map q (𝓝 (t i)) = map q' (𝓝 (v i)) := by
  intro q q'
  have hh : ∀ᶠ i in l, ∀ e ∈ markings A.D B.D (A.u (t i)) (B.u (v i)), e ∈ Γ →
      Varies q (t i) → Varies q' (v i) → map q (𝓝 (t i)) = map q' (𝓝 (v i)) := by
    apply h.uniform (A.limits.comp ht) (B.limits.comp hv)
    intro e c K hc he
    by_cases hmem : e ∈ Γ
    · have hu := eventually_germ_eq hs hΓ A.lift B.lift A.loop B.loop hmem A.pos B.pos hc he K
      filter_upwards [(A.limits.comp ht).eventually hu,(B.limits.comp hv).eventually self_mem_nhdsWithin]
        with i hu hn hm hb _
      have hr := hu _ hn hb (fun p => (columnSpace_mul ..).trans (hm.2.2 p))
      simpa only [Function.comp_apply,A.covers,B.covers] using hr
    exact .of_forall fun _ _ _ ht => (hmem ht).elim
  filter_upwards [ht.eventually (A.tracked hs hΓ),hv.eventually (B.tracked hs hΓ),hh] with i ha hb hh he
  obtain ⟨C,hC,he₁⟩ := ha
  obtain ⟨D,hD,he₂⟩ := hb
  have heq := congrArg Subtype.val (he₁.trans (he.trans he₂.symm))
  obtain ⟨e,he,hf⟩ := (mk_eq_iff Γ C.val D.val).mp heq
  rw [hC,hD] at hf
  exact hh e ⟨hI e he,hQ e he,fun p => (hf p).symm⟩ he

include hs hQ hI in
theorem count_eq (h : Rigid A.D A.D) (ht : Tendsto t l (𝓝[≠] 0)) (hv : Tendsto v l (𝓝[≠] 0)) :
    ∀ᶠ i in l, V.periodStabilizerCount hΓ (f (t i)) = V.periodStabilizerCount hΓ (f (v i)) := by
  have h₁ := h.markings_self (A.limits.comp ht) (A.limits.comp hv)
  have h₂ := h.markings_self (A.limits.comp hv) (A.limits.comp ht)
  filter_upwards [ht.eventually (A.tracked hs hΓ),hv.eventually (A.tracked hs hΓ),h₁,h₂] with i ha hb h₁ h₂
  obtain ⟨C,hC,he₁⟩ := ha
  obtain ⟨D,hD,he₂⟩ := hb
  rw [V.periodStabilizerCount_eq hΓ C.val (congrArg Subtype.val he₁),
    V.periodStabilizerCount_eq hΓ D.val (congrArg Subtype.val he₂)]
  have he (u) (F : V.hodgeDomain x) (hF : F.val.val = A.frame u) (e : RationalChange d) :
      e ∈ flagStabilizer Γ F.val ↔ e ∈ Γ ∧ e ∈ markings A.D A.D (A.u u) (A.u u) := by
    change (_ ∧ ∀ p, _ '' step V.label F.val.val p = step V.label F.val.val p) ↔ _
    rw [hF]
    exact ⟨fun h => ⟨h.1,hI _ h.1,hQ _ h.1,h.2⟩,fun h => ⟨h.1,h.2.2.2⟩⟩
  have hh : flagStabilizer Γ C.val = flagStabilizer Γ D.val := by
    ext e
    rw [he _ C hC,he _ D hD]
    exact and_congr_right fun _ => ⟨fun h => h₁ h,fun h => h₂ h⟩
  rw [hh]

end ZilberPink.Coordinates.LogPair.Branch
