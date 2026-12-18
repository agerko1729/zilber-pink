import ZilberPink.CompactArcs
import ZilberPink.CompactPeriodImage
import ZilberPink.FlagStabilizer

/-!
# Pulling back finitely many period classes

Near a polarized frame its own class is tested by equality of
filtrations. This remains true at flags with nontrivial
stabilizers. Consequently on a smooth projective base the
preimage of any finite set of periods is algebraic.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {F : Set (PolarizedQuotient w a Q Γ)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (C : polarizedFrames w a Q)

include hQ hI

theorem eventually_mk_eq_center :
    ∀ᶠ B in 𝓝 C, mk Γ B = mk Γ C ↔ flagMatch a B.val C.val = 0 := by
  have ht : Tendsto (fun B => (C, B)) (𝓝 C) (𝓝 (C, C)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (eventually_mk_eq_iff_stabilizer hQ hI C)] with B h
  rw [flagMatch_eq_zero a B.property.1 C.property.1]
  constructor
  · intro he
    obtain ⟨e, hh⟩ := h.mp he.symm
    exact fun p => (hh p).trans (e.property.2 p)
  · intro he
    exact (mk_eq_iff Γ B C).mpr ⟨1, Γ.one_mem, fun p => (he p).symm.trans (one_step_image _ _ _).symm⟩

theorem exists_equations_of_finite (hF : F.Finite) :
    ∃ S : Set (Mat r), ZerosAt S C.val ∧ ∀ᶠ B in 𝓝 C, mk Γ B ∈ F ↔ B.val ∈ S := by
  letI := t2Space (w := w) (a := a) Γ hQ hI
  have ht := (isOpenQuotientMap Γ hQ).continuous.tendsto C
  by_cases hc : mk Γ C ∈ F
  swap
  · refine ⟨∅, ZerosAt.empty, ?_⟩
    filter_upwards [ht.eventually (hF.isClosed.isOpen_compl.mem_nhds hc)] with B h
    exact iff_of_false h (notMem_empty _)
  let f := fun B => flagMatch a B C.val
  have hid : AnalyticAt ℂ (fun (B : Mat r) i j => B i j) C.val := analyticAt_id
  have hf : AnalyticAt ℂ f C.val := analyticAt_flagMatch a
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hid i) j) (fun _ _ => analyticAt_const)
  refine ⟨f ⁻¹' {0}, (ZerosAt.singleton 0 _).preimage hf rfl, ?_⟩
  have hn : mk Γ C ∉ F \ {mk Γ C} := fun h => h.2 rfl
  have hd : IsClosed (F \ {mk Γ C}) := (hF.subset diff_subset).isClosed
  filter_upwards [ht.eventually (hd.isOpen_compl.mem_nhds hn), eventually_mk_eq_center hQ hI C] with B h he
  change mk Γ B ∈ F ↔ flagMatch a B.val C.val = 0
  rw [← he]
  exact ⟨fun hB => by_contra fun hn => h ⟨hB, hn⟩, fun hB => hB.symm ▸ hc⟩

end ZilberPink.Coordinates.PolarizedQuotient

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter PolarizedQuotient Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {F : Set (PolarizedQuotient V.weight V.label (V.Q z) Γ)}

include hQ hI

theorem analytic_period_preimage_finite (hF : F.Finite) :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' (forget Γ '' F)) := by
  intro d f hf
  obtain ⟨B, hB, he⟩ := V.polarizedPeriodMap_plot_lift hΓ hf
  obtain ⟨C, hC, _⟩ := he.self_of_nhds
  obtain ⟨S, hS, ht⟩ := exists_equations_of_finite hQ hI C hF
  rw [nhds_subtype, hC] at ht
  obtain ⟨O, hO, ho⟩ := mem_comap.mp ht
  apply (hS.preimage hB hC.symm).congr
  filter_upwards [he, hB.continuousAt.tendsto.eventually hO] with t ht hv
  obtain ⟨D, hD, he⟩ := ht
  have hh : PolarizedQuotient.mk Γ D ∈ F ↔ D.val ∈ S := ho (a := D) (show D.val ∈ O by rwa [hD])
  change B t ∈ S ↔ V.chosenPeriodMap hΓ (f t) ∈ forget Γ '' F
  rw [← hD, ← hh, he, ← (forget_injective Γ).mem_set_image, V.forget_polarizedPeriodMap, M.value_point]

theorem isClosed_period_preimage_finite (hs : M.Smooth) (hp : M.Projective) (hF : F.Finite) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' (forget Γ '' F)) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (V.analytic_period_preimage_finite hΓ hQ hI hF) hp hs.2

end ZilberPink.Coordinates.Variation
