import ZilberPink.QuotientRegularDefs
import ZilberPink.FlagStabilizer

/-!
# Symmetric functions of nearby representatives

Normalize all translates by the central stabilizer in one flag
slice. For two equivalent frames in a fixed open neighborhood
these representatives agree up to permutation. Thus every sum
of analytic functions of them defines a quotient germ.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} (C : polarizedFrames w a Q)

private def Normalized (e : flagStabilizer Γ C) (B : polarizedFrames w a Q) (R : Mat r) : Prop :=
  R ∈ flagSlice a (polarizedFrames w a Q) C.val ∧
    ∀ p, step a (C.val * R) p = e.val.l.mulVec '' step a B.val p

private theorem normalized_transport
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) (e : flagStabilizer Γ C) :
    ∃ f : Mat r → Mat r, AnalyticAt ℂ f C.val ∧ f C.val = 1 ∧
      ∀ᶠ B in 𝓝 C, Normalized C e B (f B.val) := by
  obtain ⟨g, hg, hg₀, h⟩ := exists_stabilizer_germ hQ e univ
  let s := LowerGauge.sliceCoordinates a C.val
  have hs := LowerGauge.analytic_sliceCoordinates a C.property.1
  have hs₀ : s C.val = 1 := LowerGauge.sliceCoordinates_self a C.property.1
  have ht : Tendsto s (𝓝 C.val) (𝓝 1) := by
    rw [← hs₀]
    exact hs.continuousAt
  refine ⟨g ∘ s, hg.comp_of_eq hs hs₀, (congrArg g hs₀).trans hg₀, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto C).eventually
    (LowerGauge.eventually_sliceCoordinates a C.property.1),
    (ht.comp (continuous_subtype_val.tendsto C)).eventually h] with B hB h
  have hm : s B.val ∈ slicePreimage Γ C univ univ :=
    mem_slicePreimage_of_transport hQ (B := B) (mem_univ _) Γ.one_mem hB.1 hB.2.1
      (fun p => (hB.2.2 p).trans (one_step_image _ _ _).symm)
  obtain ⟨⟨R, _, hR⟩, he⟩ := h hm
  change R.val = (g ∘ s) B.val at hR
  refine ⟨hR ▸ R.property.1, fun p => ?_⟩
  exact (he p).trans (congrArg (e.val.l.mulVec '' ·) (hB.2.2 p))

/-- A local list of representatives with repetitions, indexed by
the central stabilizer. The matrices are filtration frames. -/
structure Representatives (Γ : Subgroup (RationalChange r)) where
  lift : flagStabilizer Γ C → Mat r → Mat r
  region : Set (polarizedFrames w a Q)
  isOpen : IsOpen region
  mem : C ∈ region
  center : ∀ e, lift e C.val = C.val
  analytic : ∀ e B, B ∈ region → AnalyticAt ℂ (lift e) B.val
  same : ∀ e B, B ∈ region → ∃ T, T.val = lift e B.val ∧ PolarizedQuotient.mk Γ T = PolarizedQuotient.mk Γ B
  permute : ∀ B ∈ region, ∀ D ∈ region, PolarizedQuotient.mk Γ B = PolarizedQuotient.mk Γ D →
    ∃ t : flagStabilizer Γ C, ∀ e, lift e D.val = lift (e * t) B.val

theorem exists_representatives
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) : Nonempty (Representatives C Γ) := by
  let K := flagStabilizer Γ C
  haveI : Finite K := finite_flagStabilizer hQ hI C
  choose f ha h₀ hf using fun e : K => normalized_transport C hQ e
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ C.val)
  let g := fun (e : K) R => L (f e R)
  have hg (e : K) : AnalyticAt ℂ (g e) C.val := (L.analyticAt _).comp (ha e)
  have hg₀ (e : K) : g e C.val = C.val := by
    change C.val * f e C.val = C.val
    rw [h₀, mul_one]
  have ht : ∀ᶠ B in 𝓝 C, ∀ e, AnalyticAt ℂ (g e) B.val :=
    eventually_all.mpr fun e => (continuous_subtype_val.tendsto C).eventually (hg e).eventually_analyticAt
  obtain ⟨U, hU, W, hW, he⟩ := mem_nhds_prod_iff.mp (eventually_mk_eq_iff_stabilizer hQ hI C)
  obtain ⟨O, hO, ho, hc⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hU hW) (ht.and (eventually_all.mpr hf)))
  refine ⟨⟨g, O, ho, hc, hg₀, fun e _ hb => (hO hb).2.1 e, ?_, ?_⟩⟩
  · intro e B hb
    have hj := (hO hb).2.2 e
    let T : polarizedFrames w a Q := ⟨_, hj.1.2.2⟩
    exact ⟨T, rfl, ((mk_eq_iff Γ B T).mpr ⟨e.val, e.property.1, hj.2⟩).symm⟩
  · intro B hB D hD hm
    obtain ⟨t, ht⟩ := (he (a := (B, D)) ⟨(hO hB).1.1, (hO hD).1.2⟩).mp hm
    refine ⟨t, fun e => congrArg L ?_⟩
    have hj := (hO hD).2.2 e
    have hk := (hO hB).2.2 (e * t)
    refine LowerGauge.eq_of_lower_step_eq C.property.1 hj.1.1 hk.1.1 hj.1.2.1 hk.1.2.1 fun p => ?_
    rw [hj.2, hk.2, ht, show (e * t).val = e.val.comp t.val from rfl, RationalChange.comp_image]

variable {C} (R : Representatives C Γ) [Fintype (flagStabilizer Γ C)]

theorem Representatives.analytic_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Mat r → E} (hf : AnalyticAt ℂ f C.val) :
    ∃ v : PolarizedQuotient w a Q Γ → E, FrameHolomorphic univ (PolarizedQuotient.mk Γ C) v ∧
      ∀ B ∈ R.region, v (PolarizedQuotient.mk Γ B) = ∑ e, f (R.lift e B.val) := by
  classical
  let F := fun B => ∑ e, f (R.lift e B)
  have ha : AnalyticAt ℂ F C.val := Finset.analyticAt_fun_sum _ fun e _ =>
    hf.comp_of_eq (R.analytic e C R.mem) (R.center e)
  let v := fun y => if h : y ∈ PolarizedQuotient.mk Γ '' R.region then F h.choose.val else 0
  have hv (B) (hB : B ∈ R.region) : v (PolarizedQuotient.mk Γ B) = F B.val := by
    have hm : PolarizedQuotient.mk Γ B ∈ PolarizedQuotient.mk Γ '' R.region := ⟨B, hB, rfl⟩
    simp only [v, dif_pos hm]
    obtain ⟨b, hb⟩ := R.permute B hB _ hm.choose_spec.1 hm.choose_spec.2.symm
    exact Fintype.sum_equiv (Equiv.mulRight b) _ _ fun e => congrArg f (hb e)
  refine ⟨v, ⟨C, rfl, F, ha, ?_⟩, hv⟩
  filter_upwards [R.isOpen.mem_nhds R.mem] with B hB _
  exact (hv B hB).symm

end ZilberPink.Coordinates.PolarizedQuotient
