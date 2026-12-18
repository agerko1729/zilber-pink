import ZilberPink.ArithmeticFiniteness
import ZilberPink.CommensurableConjugate
import ZilberPink.RemarkingDomain

/-!
# Arithmetic levels under a rational change of reference lattice

Conjugation identifies the generic groups and the domain stabilizers.
On their integral points it gives commensurability. Thus the level
condition is unchanged in either direction.
-/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open Set DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {z : X} (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem conj_mem_genericGroup_iff (t : RationalChange r) :
    (D.e * t * D.e⁻¹).l ∈ (D.variation hs).genericGroup z ↔ t.l ∈ V.genericGroup z := by
  change D.e.act t.l ∈ (D.variation hs).genericGroup z ↔ _
  rw [D.genericGroup_eq hs]
  exact (Function.LeftInverse.injective D.e.reverse_act).mem_set_image

theorem conj_mem_domainStabilizer_iff (t : RationalChange r) :
    D.e * t * D.e⁻¹ ∈ (D.variation hs).domainStabilizer z ↔ t ∈ V.domainStabilizer z := by
  have hi : Function.LeftInverse (D.e.v * ·) (D.e.l * ·) :=
    fun _ => by simp only [← mul_assoc, D.e.vl, one_mul]
  have hu : Function.RightInverse (D.e.v * ·) (D.e.l * ·) :=
    fun _ => by simp only [← mul_assoc, D.e.lv, one_mul]
  have hf (B : Mat r) : D.e.l * B ∈ frames ((D.variation hs).hodgeDomain z) ↔
      B ∈ frames (V.hodgeDomain z) := by
    rw [D.frames_hodgeDomain_eq hs]
    exact hi.injective.mem_set_image
  have he (B : Mat r) : (D.e * t * D.e⁻¹).l * (D.e.l * B) = D.e.l * (t.l * B) := by
    rw [← mul_assoc, ← RationalChange.mul_l, inv_mul_cancel_right, RationalChange.mul_l, mul_assoc]
  constructor
  · intro h B
    simpa only [he, hf] using h (D.e.l * B)
  · intro h A
    obtain ⟨B, rfl⟩ := hu.surjective A
    rw [he, hf, hf]
    exact h B

theorem domainStabilizer_eq :
    (D.variation hs).domainStabilizer z = D.e.conjugateGroup (V.domainStabilizer z) := by
  ext t
  rw [D.e.mem_conjugateGroup, ← D.conj_mem_domainStabilizer_iff hs]
  simp [mul_assoc]

private theorem commensurable_of_iff (e : RationalChange r) {H K : Subgroup (RationalChange r)}
    (hH : ∀ t ∈ H, t.integral) (hK : ∀ t ∈ K, t.integral)
    (h : ∀ t : RationalChange r, t.integral → (e * t * e⁻¹).integral → (e * t * e⁻¹ ∈ K ↔ t ∈ H)) :
    Subgroup.Commensurable (e.conjugateGroup H) K := by
  refine e.commensurable_of_conjugate_integral hH hK (fun t ht hi => (h t (hH t ht) hi).mpr ht) ?_
  intro t ht hi
  have he := h _ hi
  rw [show e * (e⁻¹ * t * e) * e⁻¹ = t by simp [mul_assoc]] at he
  exact (he (hK t ht)).mp ht

theorem commensurable_integralGenericGroup :
    Subgroup.Commensurable (D.e.conjugateGroup (V.integralGenericGroup hs z))
      ((D.variation hs).integralGenericGroup hs z) := by
  refine commensurable_of_iff D.e (fun _ h => h.1) (fun _ h => h.1) fun t ht he => ?_
  simp only [mem_integralGenericGroup, ht, he, true_and, D.conj_mem_genericGroup_iff hs]

theorem commensurable_integralDomainGroup :
    Subgroup.Commensurable (D.e.conjugateGroup (V.integralDomainGroup hs z))
      ((D.variation hs).integralDomainGroup hs z) := by
  refine commensurable_of_iff D.e (fun _ h => h.1.1) (fun _ h => h.1.1) fun t ht he => ?_
  simp only [integralDomainGroup, Subgroup.mem_inf, mem_integralGenericGroup, ht, he, true_and,
    D.conj_mem_genericGroup_iff hs, D.conj_mem_domainStabilizer_iff hs]

variable {Γ : Subgroup (RationalChange r)}

theorem arithmeticLevel_iff :
    (D.variation hs).ArithmeticLevel hs z (D.e.conjugateGroup Γ) ↔ V.ArithmeticLevel hs z Γ := by
  have hc := D.commensurable_integralDomainGroup hs
  have he := D.e.commensurable_conjugateGroup_iff (V.integralDomainGroup hs z) Γ
  simp only [ArithmeticLevel, preservesDomain_iff, D.domainStabilizer_eq hs]
  constructor
  · rintro ⟨h, ht⟩
    have hg := D.e⁻¹.conjugateGroup_mono h
    rw [RationalChange.inv_conjugateGroup, RationalChange.inv_conjugateGroup] at hg
    exact ⟨hg, he.mp (hc.trans ht)⟩
  · exact fun h => ⟨D.e.conjugateGroup_mono h.1, hc.symm.trans (he.mpr h.2)⟩

theorem arithmeticLevel (hl : V.ArithmeticLevel hs z Γ) :
    (D.variation hs).ArithmeticLevel hs z (D.e.conjugateGroup Γ) :=
  (D.arithmeticLevel_iff hs).mpr hl

end ZilberPink.Coordinates.Variation.ReferenceLattice
