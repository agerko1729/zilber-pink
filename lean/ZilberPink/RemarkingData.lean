import ZilberPink.LatticeRemarking

/-!
# Independence of the numerical data from the reference lattice

For group and domain directions conjugate the Lie algebra and
the flag stabilizer by the rational change of coordinates.
For period directions compare the derivative kernels in the
two preferred markings of the center of each plot.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem periodTest_iff_preferred (V : Variation M r) (Z : Set X) (k : ℕ) :
    V.periodTest Z k ↔ ∃ f : Vec k → X, M.Plot f ∧ (∀ᶠ t in 𝓝 0, f t ∈ Z) ∧
      ∃ B, HorizontalFrame V.label (V.H (f 0) ∘ f) B ∧ flagKernel V.label B ⊆ {0} := by
  constructor
  · intro h
    obtain ⟨f, hf, hz, ht⟩ := (V.periodTest_iff_all_frames Z k).mp h
    have hi := V.covers (f 0)
    obtain ⟨B, hb⟩ := V.transversality (f 0) k f hf (hf.eventually_of_near (V.openPatch _ _ hi))
    exact ⟨f, hf, hz, B, hb, ht (f 0) hi B hb⟩
  · rintro ⟨f, hf, hz, B, hb, hk⟩
    have hp := hf.eventually_of_near (V.openPatch _ _ (V.covers (f 0)))
    exact ⟨f 0, f, B, hf, hp.and hz, hb, hk⟩

namespace ReferenceLattice

variable [IrreducibleSpace X] {V : Variation M r} {z : X} (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem groupTest_eq : (D.variation hs).groupTest = V.groupTest := by
  funext Z k
  apply propext
  unfold groupTest
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact ((D.marking x).group_rank (fun _ => (columnSpace_mul _ _ _).symm)).symm

theorem domainTest_eq : (D.variation hs).domainTest = V.domainTest := by
  funext Z k
  apply propext
  unfold domainTest
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact ((D.marking x).domain_rank (fun _ => (columnSpace_mul _ _ _).symm)
    (fun _ => (columnSpace_mul _ _ _).symm)).symm

theorem periodTest_eq : (D.variation hs).periodTest = V.periodTest := by
  let W := D.variation hs
  funext Z k
  apply propext
  change W.periodTest Z k ↔ V.periodTest Z k
  rw [W.periodTest_iff_preferred, V.periodTest_iff_preferred]
  refine exists_congr fun f => and_congr_right fun hf => and_congr_right fun _ => ?_
  let i := f 0
  have he {A B : Vec k → Mat r} (hA : HorizontalFrame V.label (V.H i ∘ f) A)
      (hB : HorizontalFrame W.label (W.H i ∘ f) B) : flagKernel V.label A = flagKernel W.label B := by
    apply (D.marking i).flagKernel_eq hA.analytic hA.flags.self_of_nhds.1 hB.analytic hB.flags.self_of_nhds.1
    filter_upwards [hA.flags, hB.flags] with t ha hb p
    rw [ha.2, hb.2]
    exact (columnSpace_mul _ _ _).symm
  constructor
  · rintro ⟨B, hb, hk⟩
    obtain ⟨A, ha⟩ := V.transversality i k f hf (hf.eventually_of_near (V.openPatch _ _ (V.covers i)))
    exact ⟨A, ha, by rw [he ha hb]; exact hk⟩
  · rintro ⟨A, ha, hk⟩
    obtain ⟨B, hb⟩ := W.transversality i k f hf (hf.eventually_of_near (W.openPatch _ _ (W.covers i)))
    exact ⟨B, hb, by rw [← he ha hb]; exact hk⟩

theorem data_eq : (D.variation hs).data = V.data := by
  unfold data
  rw [D.domainTest_eq hs, D.periodTest_eq hs, D.groupTest_eq hs]

end ReferenceLattice
end ZilberPink.Coordinates.Variation
