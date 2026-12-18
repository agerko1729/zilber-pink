import ZilberPink.AnalyticZeroSections
import ZilberPink.CompactPeriodImage
import ZilberPink.PeriodPieces
import ZilberPink.FlagMatch

/-!
# Pullbacks of period images

Pull back the period image to open sets of local flag parameters.
Equality of periods is a countable union of holomorphic relations
with the marked pieces of the source. Their projections cover
the pullback by holomorphic images of open sets.
-/

namespace ZilberPink.Coordinates

open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise

variable {k : ℕ}

private theorem parametrizations_of_local {S : Set (Vec k)}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, AnalyticParametrizations (S ∩ U)) :
    AnalyticParametrizations S := by
  choose U hU hp using h
  obtain ⟨C, hc, hC⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  letI := hc.to_subtype
  have he : S = ⋃ i : C, S ∩ U i.val.val i.val.property := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (hC hy)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hy, hu⟩
    · intro hy
      obtain ⟨_, hy, _⟩ := mem_iUnion.mp hy
      exact hy
  exact he.symm ▸ AnalyticParametrizations.iUnion fun i : C => hp i.val.val i.val.property

private theorem parametrizations_match {r : ℕ} {a : Fin r → ℤ} {Γ : Subgroup (RationalChange r)}
    {U : Set (Vec k)} {A B : Vec k → Mat r} (ho : IsOpen U)
    (ha : AnalyticOnNhd ℂ A U) (hb : AnalyticOnNhd ℂ B U) :
    AnalyticParametrizations {t ∈ U | ∃ e ∈ Γ, flagMatch a (A t) (e.l * B t) = 0} := by
  let S (e : Γ) := {t ∈ U | ∀ i, flagMatch a (A t) (e.val.l * B t) i = 0}
  have hS (e : Γ) : AnalyticParametrizations (S e) := by
    refine analytic_zero_parametrizations ho fun i t ht => ?_
    have hm : AnalyticAt ℂ (fun t => e.val.l * B t) t :=
      ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.val.l)).analyticAt _).comp (hb t ht)
    exact analyticAt_pi_iff.mp (analyticAt_flagMatch a
      (fun j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (ha t ht) j))
      (fun j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hm j))) i
  have he : {t ∈ U | ∃ e ∈ Γ, flagMatch a (A t) (e.l * B t) = 0} = ⋃ e, S e := by
    ext t
    constructor
    · rintro ⟨ht, e, he, hz⟩
      exact mem_iUnion.mpr ⟨⟨e, he⟩, ht, congrFun hz⟩
    · intro h
      obtain ⟨e, ht, hz⟩ := mem_iUnion.mp h
      exact ⟨ht, e.val, e.property, funext hz⟩
  rw [he]
  exact AnalyticParametrizations.iUnion hS

private theorem mk_eq_iff_match {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    (Γ : Subgroup (RationalChange r)) (A B : polarizedFrames w a Q) :
    PolarizedQuotient.mk Γ A = PolarizedQuotient.mk Γ B ↔
      ∃ e ∈ Γ, flagMatch a A.val (e.l * B.val) = 0 := by
  rw [eq_comm, PolarizedQuotient.mk_eq_iff]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  have hd : (e.l * B.val).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero e.det_left_ne_zero B.property.1
  rw [flagMatch_eq_zero a A.property.1 hd]
  exact forall_congr' fun p => by rw [show step a (e.l * B.val) p = e.l.mulVec '' step a B.val p from columnSpace_mul ..]

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  {Y : Subvariety X}

private theorem parametrizations_piece (c : V.PeriodPiece Y)
    {F : Vec k → polarizedFrames V.weight V.label (V.Q z)} {U : Set (Vec k)}
    (ho : IsOpen U) (hf : AnalyticOnNhd ℂ (fun t => (F t).val) U) :
    AnalyticParametrizations {t ∈ U | ∃ u ∈ c.U,
      PolarizedQuotient.mk Γ (F t) = V.polarizedPeriodMap hΓ (M.point (c.g u))} := by
  let m := finrank ℂ (Vec k × Vec c.d)
  let A : Vec m ≃L[ℂ] Vec k × Vec c.d :=
    (finBasis ℂ (Vec k × Vec c.d)).equivFun.symm.toContinuousLinearEquiv
  let p := fun y => (A y).1
  let q := fun y => (A y).2
  have hp (x) : AnalyticAt ℂ p x := analyticAt_fst.comp (A.toContinuousLinearMap.analyticAt x)
  have hq (x) : AnalyticAt ℂ q x := analyticAt_snd.comp (A.toContinuousLinearMap.analyticAt x)
  let S := {x : Vec m | p x ∈ U ∧ q x ∈ c.U ∧
    PolarizedQuotient.mk Γ (F (p x)) = V.polarizedPeriodMap hΓ (M.point (c.g (q x)))}
  have hS : AnalyticParametrizations S := by
    refine parametrizations_of_local fun x hx => ?_
    obtain ⟨B, hB, h⟩ := V.polarizedPeriodMap_plot_lift hΓ (c.plot (q x) hx.2.1)
    let v := fun y => q y - q x
    have hv : AnalyticAt ℂ v x := (hq x).sub analyticAt_const
    have hv' : v x = 0 := sub_self _
    have hv'' : Tendsto v (𝓝 x) (𝓝 0) := hv' ▸ hv.continuousAt.tendsto
    let G := B ∘ v
    have hg : AnalyticAt ℂ G x := hB.comp_of_eq hv hv'
    have he : ∀ᶠ y in 𝓝 x, p y ∈ U ∧ q y ∈ c.U ∧ AnalyticAt ℂ G y ∧
        ∃ D : polarizedFrames V.weight V.label (V.Q z), D.val = G y ∧
          PolarizedQuotient.mk Γ D = V.polarizedPeriodMap hΓ (M.point (c.g (q y))) := by
      filter_upwards [(hp x).continuousAt (ho.mem_nhds hx.1), (hq x).continuousAt (c.isOpen.mem_nhds hx.2.1),
        hg.eventually_analyticAt, hv''.eventually h] with y hy hy' ha hd
      obtain ⟨D, hd, he⟩ := hd
      have heq : q x + v y = q y := by simp [v]
      exact ⟨hy, hy', ha, D, hd, by simpa only [heq] using he⟩
    obtain ⟨W, hw, hw', hmem⟩ := mem_nhds_iff.mp he
    refine ⟨W, hw'.mem_nhds hmem, ?_⟩
    have heq : S ∩ W = {y ∈ W | ∃ e ∈ Γ, flagMatch V.label (F (p y)).val (e.l * G y) = 0} := by
      ext y
      by_cases hy : y ∈ W
      · obtain ⟨hu, hc, _, D, hd, he⟩ := hw hy
        simp only [S, mem_inter_iff, mem_setOf_eq, hu, hc, hy, true_and, and_true, ← he, ← hd, mk_eq_iff_match]
      · simp only [mem_inter_iff, mem_setOf_eq, hy, and_false, false_and]
    rw [heq]
    exact parametrizations_match hw' (fun y hy => (hf _ (hw hy).1).comp (hp y)) (fun _ hy => (hw hy).2.2.1)
  have heq : {t ∈ U | ∃ u ∈ c.U,
      PolarizedQuotient.mk Γ (F t) = V.polarizedPeriodMap hΓ (M.point (c.g u))} = p '' S := by
    ext t
    constructor
    · rintro ⟨ht, u, hu, he⟩
      refine ⟨A.symm (t, u), ?_, ?_⟩
      · simpa only [S, mem_setOf_eq, p, q, A.apply_symm_apply] using And.intro ht (And.intro hu he)
      · simp only [p, A.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx.1, q x, hx.2⟩
  rw [heq]
  exact hS.image fun x _ => hp x

theorem parametrizations_period_preimage
    {F : Vec k → polarizedFrames V.weight V.label (V.Q z)} {U : Set (Vec k)}
    (ho : IsOpen U) (hf : AnalyticOnNhd ℂ (fun t => (F t).val) U) (Y : Subvariety X) :
    AnalyticParametrizations {t ∈ U | PolarizedQuotient.mk Γ (F t) ∈ V.polarizedPeriodImage hΓ Y} := by
  obtain ⟨C, hc, he⟩ := V.countable_period_pieces Y
  letI := hc.to_subtype
  let S (c : C) := {t ∈ U | ∃ u ∈ c.val.U,
    PolarizedQuotient.mk Γ (F t) = V.polarizedPeriodMap hΓ (M.point (c.val.g u))}
  have hp (c : C) : AnalyticParametrizations (S c) := V.parametrizations_piece hΓ c.val ho hf
  have heq : {t ∈ U | PolarizedQuotient.mk Γ (F t) ∈ V.polarizedPeriodImage hΓ Y} = ⋃ c, S c := by
    rw [V.polarizedPeriodImage_eq_image]
    ext t
    constructor
    · rintro ⟨ht, x, hx, hf⟩
      obtain ⟨c, hc, u, hu, he⟩ := he (M.value x) hx
      exact mem_iUnion.mpr ⟨⟨c, hc⟩, ht, u, hu, by rw [he, M.point_value, hf]⟩
    · intro h
      obtain ⟨c, ht, u, hu, he⟩ := mem_iUnion.mp h
      exact ⟨ht, _, c.val.lands u hu, he.symm⟩
  rw [heq]
  exact AnalyticParametrizations.iUnion hp

end Variation
end ZilberPink.Coordinates
