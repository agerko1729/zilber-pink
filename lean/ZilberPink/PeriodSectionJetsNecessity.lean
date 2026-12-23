import ZilberPink.PeriodSectionJetsMarking

/-!
# Why arithmetic models give algebraic sampled spaces

The sharp comparison bound preserves every twist of the
normalized extension. The gauges to the arithmetic model
need only be regular away from the punctures.
-/

/-!
## From algebraic section jets to an arithmetic model

The node coordinates make the filtration standard and
the bracket algebraic. The only simultaneous test among
the distinct nodes is algebraicity of the space of jets.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {c a : Fin r → ℤ} {A B : ℂ → Mat r} {U V C : Data r}
    {M : Numerators r} {b d m : ℕ} (D : Frame P A U b)

def Frame.Algebraic (S : Finset ℂ) (c a : Fin r → ℤ) : Prop :=
  ∃ C T W, Marking S c U C T W ∧ AlgebraicBracket S C ∧ AlgebraicSpace (space S a A (D.mark T))

theorem Frame.atNodes (E : Frame P B V b) (hs : ∀ z ∈ S, z ∉ P)
    (hd : ∀ i j, a i - a j ≤ d) {T W K L : ℂ → Mat r}
    (h : Marking S c U C T K) (k : Marking S c V C W L)
    (he : space S a A (D.mark T) = space S a B (E.mark W)) :
    AtNodes c U V (d+(r+1)*b) S := by
  obtain ⟨Q,hQ,hq⟩ := D.compare E hs hd (fun z hz => det_ne_zero_of_right_inverse (k z hz).right) he.le
  obtain ⟨R,hR,hr⟩ := E.compare D hs hd (fun z hz => det_ne_zero_of_right_inverse (h z hz).right) he.ge
  exact ⟨Q,R,hQ,hR,fun z hz => ⟨(hq z hz).1,(hr z hz).1,agreement_compare (h z hz) (k z hz)
    (hq z hz).2 (hr z hz).2⟩⟩

theorem Frame.arithmetic_of_algebraic (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hs : ∀ t ∈ S, IsAlgebraic ℚ t) (ho : ∀ t ∈ S, t ∉ P) (hh : ∀ i j, a i - a j ≤ d)
    (hm : Numerator P U M) (hM : BoundedBy M m) (hr : RationalInParameter P U)
    (hn : P.card + m + 2*(d+(r+1)*b) < S.card) (h : D.Algebraic S c a) :
    ArithmeticModel P c U := by
  obtain ⟨C,T,W,hk,hc,he⟩ := h
  apply (arithmeticModel_iff_invariant hp hr).mpr
  intro σ
  have H : space S a A (D.mark T) =
      space S a (conjugate σ A) ((D.acted hp σ).mark (conjugate σ T)) := by
    rw [D.mark_acted hp σ]
    exact (algebraic_iff_eq hs).mp he σ
  have ht := D.atNodes (D.acted hp σ) ho hh hk (hk.acted hs hc σ) H
  have hu := (poly_iff_nodes hm (hm.acted hp σ) hM (fun i => map_degree σ (hM i)) ho hn).mpr ht
  exact hu.iso hm (hm.acted hp σ)

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-! ## Algebraicity from an arithmetic frame -/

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
