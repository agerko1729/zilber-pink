import ZilberPink.IntegralPresentation
import ZilberPink.SeparatedSlice

/-!
# Torsion-free actions and full period rank

At a locally separated flag, regularity of the domain slice
descends to regularity of the whole domain quotient. In
particular the quotient is regular throughout at torsion-free
level. If the period image is dense and has full rank, both
atypical classes are empty.
-/

namespace ZilberPink.Coordinates

open Set Filter ComplexGerms DomainQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {Γ : Subgroup (RationalChange r)}

theorem RationalChange.torsionFree_conjugateGroup (e : RationalChange r)
    (hfree : ∀ t ∈ Γ, IsOfFinOrder t → t = 1) :
    ∀ t ∈ e.conjugateGroup Γ, IsOfFinOrder t → t = 1 := by
  rintro _ ⟨t, ht, rfl⟩ hf
  have hi : Function.Injective (MulAut.conj e).toMonoidHom := (MulAut.conj e).injective
  rw [hfree t ht (hi.isOfFinOrder_iff.mp hf), map_one]

namespace PolarizedQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem locallySeparated_of_torsionFree
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (A : Set (PolarizedQuotient w a Q Γ)) (C : polarizedFrames w a Q) : LocallySeparated A C := by
  filter_upwards [eventually_mk_eq_iff_stabilizer hQ hI C] with t ht _ he p
  obtain ⟨e, hf⟩ := ht.mp he
  have hh := hfree _ e.property.1 (isOfFinOrder_of_stabilizes Γ hQ hI C e.property.1 e.property.2)
  rw [hf, hh, one_step_image]

end PolarizedQuotient

namespace DomainQuotient

open PolarizedQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {D : Set (polarizedFrames w a Q)}

/-- The full region and the domain have the same lowering slice germ. -/
theorem LocallySaturated.slice_germ (hD : LocallySaturated Γ D) (C : D) :
    BiholomorphicAt (flagSlice a (frames D) C.val.val) 1
      (slicePreimage Γ C.val univ (mk Γ '' D)) 1 := by
  refine ⟨id, id, analyticAt_id, analyticAt_id, rfl, rfl, ?_, ?_⟩
  · refine Eventually.of_forall fun R hR => ?_
    obtain ⟨hd, hl, B, hB, he⟩ := hR
    let T : sliceDomain C.val univ := ⟨R, ⟨hd, hl, he ▸ B.property⟩, mem_univ _⟩
    have ht : B = sliceFrame C.val univ T := Subtype.ext he
    exact ⟨⟨T, ⟨B, hB, congrArg (mk Γ) ht⟩, rfl⟩, rfl⟩
  · have hh := hD C.val C.property
    rw [nhds_subtype] at hh
    obtain ⟨U, hu, hv⟩ := mem_comap.mp hh
    have hm : Tendsto (C.val.val * ·) (𝓝 (1 : Mat r)) (𝓝 C.val.val) := by
      have hc : Continuous (C.val.val * ·) := continuous_const.mul continuous_id
      simpa only [mul_one] using hc.tendsto 1
    filter_upwards [hm.eventually hu] with R hR hs
    obtain ⟨he, hf, hd, hl⟩ := lowerFrame_spec hs
    have hh' : (lowerFrame C.val R).val ∈ U := he.symm ▸ hR
    have ht : lowerFrame C.val R ∈ D := hv (a := lowerFrame C.val R) hh' hf
    exact ⟨⟨hd, hl, lowerFrame C.val R, ht, he⟩, rfl⟩

theorem regular_univ_of_locallySeparated
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hD : LocallySaturated Γ D) (C : D) (hs : LocallySeparated (mk Γ '' D) C.val)
    (hr : RegularAt (flagSlice a (frames D) C.val.val) 1 k) :
    Regular univ (project (Γ := Γ) C) k := by
  rw [regular_iff _ hQ hD, image_univ, Subtype.range_val]
  exact regularQuotient_of_locallySeparated hQ hs ((hD.slice_germ C).regularAt hr)

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X}

theorem regular_hodgeDomain_torsionFree
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (x : DomainQuotient Γ (V.hodgeDomain z)) : Regular univ x (V.data.a (whole X)).toNat := by
  obtain ⟨C, rfl⟩ := surjective_project x
  exact regular_univ_of_locallySeparated hQ (V.hodgeDomain_locallySaturated hQ hN hs) C
    (PolarizedQuotient.locallySeparated_of_torsionFree hQ hI hfree _ C.val) (V.hodgeDomain_regular hs z C)

theorem regular_domain_torsionFree (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (x : DomainQuotient Γ (V.hodgeDomain z)) : Regular univ x (V.data.a (whole X)).toNat := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  have he : P.identification.homeo '' univ = univ := by
    rw [image_univ, P.identification.homeo.surjective.range_eq]
  apply (P.acts.regular_iff he rfl).mpr
  rw [← P.lattice.data_eq hs]
  exact (P.lattice.variation hs).regular_hodgeDomain_torsionFree P.isometry P.integral P.normalizes hs
    (P.lattice.e.torsionFree_conjugateGroup hfree) (P.identification.homeo x)

/-- Density is sufficient for the closure test whenever the
domain quotient itself is regular. -/
theorem hodgeSingular_empty_of_dense (hΓ : V.monodromyGroup z ≤ Γ)
    (hr : ∀ x : DomainQuotient Γ (V.hodgeDomain z), ∃ k, Regular univ x k)
    (hf : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    V.hodgeSingular hΓ = ∅ := by
  unfold hodgeSingular domainSingular
  rw [hf]
  apply eq_empty_of_forall_notMem
  rintro _ ⟨x, ⟨_, h⟩, _⟩
  exact h (hr x)

theorem hodgeConclusion_of_regular_full (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hr : ∀ x : DomainQuotient Γ (V.hodgeDomain z), ∃ k, Regular univ x k)
    (hp : V.data.p (whole X) = V.data.a (whole X))
    (hf : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  refine V.chosen_empty_of_tests hΓ hs ?_ (V.imageNumerical_empty_of_full hs hp.ge z)
  rw [V.hodgeSingular_empty_of_dense hΓ hr hf, preimage_empty]

theorem hodgeConclusion_of_full_torsionFree (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hp : V.data.p (whole X) = V.data.a (whole X))
    (hf : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.hodgeConclusion_of_regular_full hs hΓ (fun x => ⟨_, V.regular_hodgeDomain_torsionFree hQ hI hN hs hfree x⟩) hp hf

theorem domainConclusion_of_full_torsionFree (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hp : V.data.p (whole X) = V.data.a (whole X))
    (hf : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.hodgeConclusion_of_regular_full hs hΓ (fun x => ⟨_, V.regular_domain_torsionFree hs hΓ hl hfree x⟩) hp hf

end Variation
end ZilberPink.Coordinates
