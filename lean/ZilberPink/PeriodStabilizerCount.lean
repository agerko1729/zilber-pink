import ZilberPink.CompactProjective
import ZilberPink.FinitePeriodPreimage
import ZilberPink.MinimalStabilizer

/-!
# Stabilizer counts on the base

A change of representative conjugates the flag stabilizer. For
integral isometries the stabilizers near a given flag are all
subgroups of the finite central stabilizer. Simultaneous flag
equations for its subsets test the upper levels of the count.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {Γ : Subgroup (RationalChange r)}

namespace PolarizedQuotient

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B C : polarizedFrames w a Q}

private theorem conj_mem_stabilizer {e : RationalChange r} (he : e ∈ Γ)
    (hf : ∀ p, step a C.val p = e.l.mulVec '' step a B.val p)
    {g : RationalChange r} (hg : g ∈ flagStabilizer Γ B) :
    e * g * e⁻¹ ∈ flagStabilizer Γ C := by
  refine ⟨Γ.mul_mem (Γ.mul_mem he hg.1) (Γ.inv_mem he), fun p => ?_⟩
  have hi (u v : RationalChange r) (S : Set (Vec r)) :
      (u * v).l.mulVec '' S = u.l.mulVec '' (v.l.mulVec '' S) := u.comp_image v S
  rw [hf, ← hi, inv_mul_cancel_right, hi, hg.2]

theorem card_flagStabilizer_eq (h : mk Γ B = mk Γ C) :
    Nat.card (flagStabilizer Γ B) = Nat.card (flagStabilizer Γ C) := by
  obtain ⟨e, he, hf⟩ := (mk_eq_iff Γ B C).mp h
  have hb (p) : step a B.val p = e⁻¹.l.mulVec '' step a C.val p :=
    (e.reverse_image (hf p).symm).symm
  have ht (g : RationalChange r) :
      g ∈ flagStabilizer Γ B ↔ e * g * e⁻¹ ∈ flagStabilizer Γ C := by
    refine ⟨conj_mem_stabilizer he hf, fun hg => ?_⟩
    simpa [mul_assoc] using conj_mem_stabilizer (Γ.inv_mem he) hb hg
  exact Nat.card_congr ((MulAut.conj e).toEquiv.subtypeEquiv ht)

/-- The order of the flag stabilizer, independent of the frame. -/
noncomputable def stabilizerCount : PolarizedQuotient w a Q Γ → ℕ :=
  Quotient.lift (fun C => Nat.card (flagStabilizer Γ C))
    (fun _ _ h => card_flagStabilizer_eq (Quotient.sound h))

@[simp] theorem stabilizerCount_mk (C : polarizedFrames w a Q) :
    stabilizerCount (mk Γ C) = Nat.card (flagStabilizer Γ C) := rfl

private theorem zerosAt_stabilizers (C : polarizedFrames w a Q) (U : Finset (RationalChange r)) :
    ZerosAt {B | ∀ e ∈ U, flagMatch a (e.l * B) B = 0} C.val := by
  let f (B : Mat r) (e : U) := flagMatch a (e.val.l * B) B
  have hid : AnalyticAt ℂ (fun (B : Mat r) i j => B i j) C.val := analyticAt_id
  have hf : AnalyticAt ℂ f C.val := by
    apply analyticAt_pi_iff.mpr
    intro e
    have hm : AnalyticAt ℂ (fun (B : Mat r) i j => (e.val.l * B) i j) C.val :=
      (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ e.val.l)).analyticAt _
    exact analyticAt_flagMatch a (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hm i) j)
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hid i) j)
  apply ((ZerosAt.singleton 0 _).preimage hf rfl).congr
  exact .of_forall fun _ => ⟨fun h e he => congrFun h ⟨e, he⟩, fun h => funext fun e => h _ e.property⟩

theorem exists_stabilizerCount_equations
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (C : polarizedFrames w a Q) (n : ℕ) :
    ∃ S : Set (Mat r), ZerosAt S C.val ∧ ∀ᶠ B in 𝓝 C, B.val ∈ S ↔ n ≤ stabilizerCount (mk Γ B) := by
  classical
  have hfin (B : polarizedFrames w a Q) : (flagStabilizer Γ B : Set (RationalChange r)).Finite :=
    finite_flagStabilizer hQ hI B
  let T := (hfin C).toFinset
  let L := T.powerset.filter (fun U => n ≤ U.card)
  let A := fun U : Finset (RationalChange r) => {B | ∀ e ∈ U, flagMatch a (e.l * B) B = 0}
  refine ⟨⋃ U ∈ L, A U, ZerosAt.biUnion L A (fun U _ => zerosAt_stabilizers C U), ?_⟩
  filter_upwards [eventually_flagStabilizer_le hQ hI C] with B hB
  have he (e : RationalChange r) (he' : e ∈ Γ) :
      flagMatch a (e.l * B.val) B.val = 0 ↔ e ∈ flagStabilizer Γ B := by
    have hd : (e.l * B.val).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero e.det_left_ne_zero B.property.1
    rw [flagMatch_eq_zero a hd B.property.1]
    exact ⟨fun h => ⟨he', fun p => (columnSpace_mul _ _ _).symm.trans (h p)⟩,
      fun h p => (columnSpace_mul _ _ _).trans (h.2 p)⟩
  change _ ↔ n ≤ (flagStabilizer Γ B : Set (RationalChange r)).ncard
  constructor
  · intro h
    obtain ⟨U, hU, h⟩ := mem_iUnion₂.mp h
    obtain ⟨hUT, hl⟩ := Finset.mem_filter.mp hU
    have hsub : (U : Set (RationalChange r)) ⊆ flagStabilizer Γ B := by
      intro e he'
      have hc := (hfin C).mem_toFinset.mp (Finset.mem_powerset.mp hUT he')
      exact (he e hc.1).mp (h e he')
    exact hl.trans ((ncard_coe_finset U).symm.le.trans (ncard_le_ncard hsub (hfin B)))
  · intro h
    refine mem_iUnion₂.mpr ⟨(hfin B).toFinset, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powerset.mpr fun _ he' => (hfin C).mem_toFinset.mpr (hB ((hfin B).mem_toFinset.mp he'))
    · rwa [ncard_eq_toFinset_card _ (hfin B)] at h
    · intro e he'
      have hb := (hfin B).mem_toFinset.mp he'
      exact (he e hb.1).mpr hb

end PolarizedQuotient

namespace Variation

open PolarizedQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {m : ℕ} {M : ProjectiveModel X m} (V : Variation M r)
    {z : X} (hΓ : V.monodromyGroup z ≤ Γ)

noncomputable def periodStabilizerCount (x : X) : ℕ :=
  stabilizerCount (V.polarizedPeriodMap hΓ (M.point x))

theorem periodStabilizerCount_eq {x : X} (C : polarizedFrames V.weight V.label (V.Q z))
    (he : PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point x)) :
    V.periodStabilizerCount hΓ x = Nat.card (flagStabilizer Γ C) := by
  rw [periodStabilizerCount, ← he, stabilizerCount_mk]

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral)
include hQ hI

theorem analytic_periodStabilizerCount (n : ℕ) :
    M.PlotAnalyticSet {x | n ≤ V.periodStabilizerCount hΓ x} := by
  intro d f hf
  obtain ⟨B, hB, he⟩ := V.polarizedPeriodMap_plot_lift hΓ hf
  obtain ⟨C, hC, _⟩ := he.self_of_nhds
  obtain ⟨S, hS, ht⟩ := exists_stabilizerCount_equations hQ hI C n
  rw [nhds_subtype, hC] at ht
  obtain ⟨O, hO, ho⟩ := mem_comap.mp ht
  apply (hS.preimage hB hC.symm).congr
  filter_upwards [he, hB.continuousAt.tendsto.eventually hO] with t ht hv
  obtain ⟨D, hD, he⟩ := ht
  have hh : D.val ∈ S ↔ n ≤ stabilizerCount (PolarizedQuotient.mk Γ D) :=
    ho (a := D) (show D.val ∈ O by rwa [hD])
  rw [hD, he] at hh
  exact hh

theorem isClosed_periodStabilizerCount (hs : M.Smooth) (hc : M.ClassicallyCompact) (n : ℕ) :
    IsClosed {x | n ≤ V.periodStabilizerCount hΓ x} :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (V.analytic_periodStabilizerCount hΓ hQ hI n)
    hc.projective hs.2

theorem bounded_periodStabilizerCount (hs : M.Smooth) (hc : M.ClassicallyCompact) :
    ∃ N : ℕ, ∀ x, V.periodStabilizerCount hΓ x ≤ N := by
  letI := M.noetherian
  let U (n : ℕ) := {x | n ≤ V.periodStabilizerCount hΓ x}ᶜ
  have ho (n : ℕ) : IsOpen (U n) := (V.isClosed_periodStabilizerCount hΓ hQ hI hs hc n).isOpen_compl
  have hcov : univ ⊆ ⋃ n, U n := fun x _ =>
    mem_iUnion.mpr ⟨V.periodStabilizerCount hΓ x + 1, Nat.not_succ_le_self _⟩
  obtain ⟨s, hf⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨s.sup id, fun x => ?_⟩
  obtain ⟨n, hn, hx⟩ := mem_iUnion₂.mp (hf (mem_univ x))
  change ¬ n ≤ V.periodStabilizerCount hΓ x at hx
  exact (le_of_not_ge hx).trans (Finset.le_sup (f := id) hn)

end Variation
end ZilberPink.Coordinates
