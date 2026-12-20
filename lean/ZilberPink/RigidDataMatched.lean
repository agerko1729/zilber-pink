import ZilberPink.RigidDataConnection
import ZilberPink.ConjugateReturnModel
import ZilberPink.RealizedFamilyPacket

/-!
# Testing the connection with an isolated tuple on the same punctured line
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

variable {V : Variation (AffineLine.model P) r} {z : punctured P} {S : Set (Path z z)}

theorem arithmetic_of_matches {A : ℂ → Mat r} {L : Mat r} (hs : Generates S)
    (hm : Matches V z S A L) (hd : L.det ≠ 0) (hn : LogarithmicEnds P A)
    (ha : ArithmeticRegular P A) : ArithmeticConnection V := by
  obtain ⟨B,C,hc,hb,_⟩ := V.exists_regular_realization
  let M := C.C (AffineLine.of z.val z.property) z.val
  have hM : M.det ≠ 0 := C.det (AffineLine.of z.val z.property)
  have hi : AnalyticOnNhd ℂ B (punctured P) := fun _ ht => C.analytic_connection ht
  have hj : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => (ConjugateReturn.data_defined ha).regular.analytic none ht
  obtain ⟨F,hf,_,hF⟩ := (hs.return_eq_iff_comparison hi hj hM hd).mp
    (fun γ hγ => (C.returnMatrix_eq_betti γ).trans (hm γ hγ).symm)
  exact (ConjugateReturn.model_iff C hb).mpr
    ⟨_,ConjugateReturn.data_defined ha,(ConjugateReturn.iso_iff hb hn).mpr ⟨F,hf,hF⟩⟩

variable {b q n e : ℕ} {p : Vec (size d l b q+r*r)} {C : Specialization.Chart p n}
    {Q B : FamilyMatrix (size d l b q) r} {N : Mat r}

section
variable [Fintype S] (H : HodgeChart C (primary d l b q) Q B (polesOf d l b q) e V z N S)

theorem HodgeChart.punctures_fixed (hp : ∀ t ∈ P, IsAlgebraic ℚ t) :
    ∀ᶠ t in 𝓝 0, H.deleted t = P := by
  have h₀ : punctures (polesOf d l b q) (base _ _ p) = P := by
    have h := H.central
    change punctures (polesOf d l b q) (base _ _ (C.g 0)) = P at h
    rwa [C.center] at h
  filter_upwards [good C] with t ht
  exact fixed_polesOf hp h₀ (specializes_base ht.2.2.1.self_of_nhds)

include H in
theorem HodgeChart.isolated_with_returns (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ z.val) :
    ∃ y : Vec (size d l b q+r*r),
      let s := base _ _ y
      let A := coeff (primary d l b q) s
      let L := FrameTuple.matrix _ _ y
      punctures (polesOf d l b q) s = P ∧ IsolatedPolarized (primary d l b q) (polesOf d l b q) z.val y ∧
        (∃ T, PolarizedRealization P A T z.val L V.weight V.label (form V z)) ∧
        L.det ≠ 0 ∧ Matches V z S A L := by
  obtain ⟨t,⟨hl,hi⟩,ht,hr,hP,hv⟩ := ((H.approach_isolated_polarized hx).and_eventually
    (H.nearby.and (H.regular_family.and ((H.punctures_fixed hp).and H.supports_near)))).exists
  refine ⟨unmark N (C.g t),?_⟩
  dsimp only
  rw [base_unmark]
  refine ⟨hP,hi,?_⟩
  rw [unmark,changeMark,matrix_pack]
  refine ⟨⟨fun u => flags C B (t,u),?_⟩,hr.det,hl.matches H.mark ht.2.1 hr.fibers.self_of_nhds.1⟩
  have he := hv hl
  change PolarizedRealization (H.deleted t) _ _ _ _ _ _ _ at he
  rwa [hP] at he

end

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
