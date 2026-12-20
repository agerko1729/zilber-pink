import ZilberPink.PeriodSectionJetsDescent

/-!
# Why arithmetic models give algebraic sampled spaces

The sharp comparison bound preserves every twist of the
normalized extension. The gauges to the arithmetic model
need only be regular away from the punctures.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag Filter DiskFlow LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {a c : Fin r → ℤ} {A B T W K : ℂ → Mat r}
    {U V C : Data r} {b : ℕ} (D : Frame P A U b)

theorem normalized_space_le (hA : NormalSplit P A a) (hB : NormalSplit P B a)
    (ho : ∀ z ∈ S, z ∉ P) (hk : Horizontal P A B K) (he : ∀ z ∈ S, W z * K z = T z) :
    space S a A T ≤ space S a B W := by
  obtain ⟨Q,hQ,hd⟩ := hA.comparison_bound hB hk
  change ∀ z ∉ P, evaluate Q z = K z at hQ
  apply space_le_of_comparison (mem_sections.mpr hd)
  intro z hz
  have hu := ho z hz
  rw [hQ z hu]
  refine ⟨?_,he z hz⟩
  unfold Between
  rw [hQ z hu]
  exact (hk z hu).congr_of_eventuallyEq ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem hu).mono hQ)

theorem algebraicBracket_of_defined (h : Defined P C) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    (hs : ∀ z ∈ S, IsAlgebraic ℚ z) (ho : ∀ z ∈ S, z ∉ P) : AlgebraicBracket S C := by
  intro z hz i j k
  apply algebraic_of_finite_orbit
  apply (Set.finite_singleton (C (some i) z j k)).subset
  rintro _ ⟨σ,rfl⟩
  have hh := (h (some i)).equivariant hp σ z (ho z hz)
  rw [σ.fix (hs z hz)] at hh
  exact Set.mem_singleton_iff.mpr (congrArg (fun M : Mat r => M j k) hh.symm)

theorem Frame.algebraic_of_arithmetic (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hs : ∀ t ∈ S, IsAlgebraic ℚ t)
    (ho : ∀ t ∈ S, t ∉ P) (hA : NormalSplit P A a) (ha : ArithmeticModel P c U) :
    D.Algebraic S c a := by
  obtain ⟨C,hC,T,W,ht,hw,he⟩ := ha
  refine ⟨C,T,W,?_,algebraicBracket_of_defined hC hp hs ho,?_⟩
  · intro z hz
    have hu := ho z hz
    exact ⟨(he z hu).1,(he z hu).2,⟨ht.filtered z hu,ht.preserves z hu⟩,hw.filtered z hu,hw.preserves z hu⟩
  apply (algebraicSpace_iff _).mpr
  intro σ v hv
  let E := D.acted hp σ
  have k : Horizontal P (conjugate σ A) (C none) (E.mark (conjugate σ T)) := by
    intro z hz
    have hu := (ht.acted hp σ).horizontal z hz
    have hh : act C σ none z = C none z := by
      simpa only [act,conjugate,σ.apply_symm_apply] using
        ((hC none).equivariant hp σ _ (off_arithmetic hp σ.symm hz)).symm
    rw [hh] at hu
    exact between_mul hu (E.backward z hz)
  let F := fun z => evaluate D.Q z * (W z * E.mark (conjugate σ T) z)
  have hk : Horizontal P (conjugate σ A) A F := fun z hz =>
    between_mul (D.forward z hz) (between_mul (hw.horizontal z hz) (k z hz))
  have hf (z) (hz : z ∈ S) : D.mark T z * F z = conjugate σ (D.mark T) z := by
    rw [← D.mark_acted hp σ]
    change (T z * evaluate D.R z) * (evaluate D.Q z * (W z * _)) = _
    rw [mul_assoc,← mul_assoc (evaluate D.R z),D.left,one_mul,← mul_assoc,(he z (ho z hz)).2,one_mul]
  exact normalized_space_le (hA.conjugate hp σ) hA ho hk hf (act_mem hs σ hv)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
