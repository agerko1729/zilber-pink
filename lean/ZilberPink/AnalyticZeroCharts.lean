import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import ZilberPink.Base

/-!
# Covering analytic zeros by maps from lower-dimensional open sets

For a holomorphic function on a connected open set, assume the
function takes at least one nonzero value. At each zero there is
an order n for which the derivative of order n vanishes and the
next one does not. A scalar component of
the former then has a regular zero. For each n we extract a
countable cover by the resulting implicit charts. Their images lie
in the original open set and may include points outside the zero set.
-/

namespace ZilberPink.Coordinates

open Filter Module Set
open scoped Topology

variable {d : ℕ} {U : Set (Vec d)} {h : Vec d → ℂ} {x : Vec d}

private abbrev Piece (d : ℕ) := (Vec (d - 1) → Vec d) × Set (Vec (d - 1))

private theorem regular_zero_chart (ho : IsOpen U) (hx : x ∈ U)
    (ha : AnalyticAt ℂ h x) (hz : h x = 0) (hn : fderiv ℂ h x ≠ 0) :
    ∃ q : Piece d, IsOpen q.2 ∧ AnalyticOnNhd ℂ q.1 q.2 ∧ MapsTo q.1 q.2 U ∧
      ∀ᶠ y in 𝓝 x, h y = 0 → y ∈ q.1 '' q.2 := by
  let D := fderiv ℂ h x
  let K := D.toLinearMap.ker
  have hD : D.toLinearMap ≠ 0 := by
    intro he
    exact hn (ContinuousLinearMap.ext (fun y => DFunLike.congr_fun he y))
  have hd : finrank ℂ K + 1 = d := by
    simpa only [Vec, finrank_pi, Fintype.card_fin] using Dual.finrank_ker_add_one_of_ne_zero hD
  let A := (finBasisOfFinrankEq ℂ K (show finrank ℂ K = d - 1 by omega)).equivFun
  let P := LinearMap.toContinuousLinearMap (A.toLinearMap.comp K.subtype.leftInverse)
  let T := D.prod P
  have hi : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hK : y ∈ K := congrArg Prod.fst hy
    have hp : A (K.subtype.leftInverse y) = 0 := congrArg Prod.snd hy
    have he : K.subtype.leftInverse y = ⟨y, hK⟩ :=
      LinearMap.leftInverse_apply_of_inj K.ker_subtype ⟨y, hK⟩
    rw [he] at hp
    exact congrArg Subtype.val (A.map_eq_zero_iff.mp hp)
  have heq : finrank ℂ (Vec d) = finrank ℂ (ℂ × Vec (d - 1)) := by
    simp only [finrank_prod, finrank_self, Vec, finrank_pi, Fintype.card_fin]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  let e := (LinearEquiv.ofBijective T.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  let J := fun y => (h y, P y)
  have hJ : AnalyticAt ℂ J x := ha.prod (P.analyticAt _)
  have hf : HasStrictFDerivAt J e.toContinuousLinearMap x :=
    ha.hasStrictFDerivAt.prodMk P.hasStrictFDerivAt
  let L := hf.localInverse J e x
  have hL : AnalyticAt ℂ L (J x) :=
    (hf.toOpenPartialHomeomorph J).analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source
      hJ hf.hasFDerivAt.fderiv
  let f := fun s : Vec (d - 1) => L (0, s)
  have hjx : J x = (0, P x) := Prod.ext hz rfl
  have hfa : AnalyticAt ℂ f (P x) :=
    hL.comp_of_eq (analyticAt_const.prod analyticAt_id) hjx.symm
  have hx' : f (P x) = x := by
    change L (0, P x) = x
    rw [← hjx]
    exact hf.localInverse_apply_image
  have hu : ∀ᶠ s in 𝓝 (P x), f s ∈ U :=
    hfa.continuousAt.eventually (ho.mem_nhds (hx'.symm ▸ hx))
  obtain ⟨V, hv, hvo, hxv⟩ := mem_nhds_iff.mp (hfa.eventually_analyticAt.and hu)
  refine ⟨(f, V), hvo, fun _ ht => (hv ht).1, fun _ ht => (hv ht).2, ?_⟩
  filter_upwards [hf.eventually_left_inverse, (P.continuous.tendsto x).eventually (hvo.mem_nhds hxv)]
    with y hy hy' hh
  refine ⟨P y, hy', ?_⟩
  change L (h y, P y) = y at hy
  rwa [hh] at hy

private theorem exists_derivative_step (hc : IsPreconnected U) (ha : AnalyticOnNhd ℂ h U)
    (hn : ∃ y ∈ U, h y ≠ 0) (hx : x ∈ U) (hz : h x = 0) :
    ∃ n : ℕ, iteratedFDeriv ℂ n h x = 0 ∧ iteratedFDeriv ℂ (n + 1) h x ≠ 0 := by
  by_contra! he
  have hall (n : ℕ) : iteratedFDeriv ℂ n h x = 0 := by
    induction n with
    | zero =>
      ext v
      simp [hz]
    | succ n ih => exact he n ih
  obtain ⟨p, r, hp⟩ := ha x hx
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun y : Vec d => y - x)).tendsto x
  have hzero : h =ᶠ[𝓝 x] 0 := by
    filter_upwards [ht.eventually (Metric.eball_mem_nhds (0 : Vec d) hp.r_pos)] with y hy
    simpa only [hall, ContinuousMultilinearMap.zero_apply, smul_zero, tsum_zero, add_sub_cancel,
      Pi.zero_apply] using (hp.hasSum_iteratedFDeriv hy).tsum_eq.symm
  obtain ⟨y, hy, hn⟩ := hn
  exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hzero hy)

private theorem derivative_zero_chart (ho : IsOpen U) (ha : AnalyticOnNhd ℂ h U)
    {n : ℕ} (hx : x ∈ U) (hz : iteratedFDeriv ℂ n h x = 0)
    (hn : iteratedFDeriv ℂ (n + 1) h x ≠ 0) :
    ∃ q : Piece d, IsOpen q.2 ∧ AnalyticOnNhd ℂ q.1 q.2 ∧ MapsTo q.1 q.2 U ∧
      ∀ᶠ y in 𝓝 x, iteratedFDeriv ℂ n h y = 0 → y ∈ q.1 '' q.2 := by
  have hex : ∃ v : Fin (n + 1) → Vec d, iteratedFDeriv ℂ (n + 1) h x v ≠ 0 := by
    by_contra! hv
    exact hn (ContinuousMultilinearMap.ext fun v => hv v)
  obtain ⟨v, hv⟩ := hex
  let L : (Vec d [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
    { toFun := fun A => A (Fin.tail v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const _ }
  let F := iteratedFDeriv ℂ n h
  have hF : AnalyticAt ℂ F x := ha.iteratedFDeriv n x hx
  have h₀ (y : Vec d) (hy : F y = 0) : (L ∘ F) y = 0 := by
    rw [Function.comp_apply, hy, map_zero]
  have hne : fderiv ℂ (L ∘ F) x ≠ 0 := by
    intro he
    apply hv
    rw [iteratedFDeriv_succ_apply_left]
    change (L.comp (fderiv ℂ F x)) (v 0) = 0
    rw [← (L.hasFDerivAt.comp x hF.differentiableAt.hasFDerivAt).fderiv, he]
    rfl
  obtain ⟨q, hq, han, hm, hlocal⟩ :=
    regular_zero_chart ho hx ((L.analyticAt _).comp hF) (h₀ _ hz) hne
  exact ⟨q, hq, han, hm, hlocal.mono fun y hy hz' => hy (h₀ y hz')⟩

/-- The zero set of a nontrivial holomorphic function on a connected
open set is covered by countably many holomorphic images of open
subsets of complex dimension one less. The images may be larger
than the zero set. In dimension zero the zero set is empty. -/
theorem exists_zero_charts {d : ℕ} {U : Set (Vec d)} (ho : IsOpen U) (hc : IsPreconnected U)
    {h : Vec d → ℂ} (ha : AnalyticOnNhd ℂ h U) (hn : ∃ x ∈ U, h x ≠ 0) :
    ∃ C : Set ((Vec (d - 1) → Vec d) × Set (Vec (d - 1))), C.Countable ∧
      (∀ q ∈ C, IsOpen q.2 ∧ AnalyticOnNhd ℂ q.1 q.2 ∧ MapsTo q.1 q.2 U) ∧
      {x ∈ U | h x = 0} ⊆ ⋃ q ∈ C, q.1 '' q.2 := by
  let B := {q : Piece d | IsOpen q.2 ∧ AnalyticOnNhd ℂ q.1 q.2 ∧ MapsTo q.1 q.2 U}
  let S := fun n => {x ∈ U | iteratedFDeriv ℂ n h x = 0 ∧ iteratedFDeriv ℂ (n + 1) h x ≠ 0}
  have aux (n : ℕ) : ∃ C : Set (Piece d), C ⊆ B ∧ C.Countable ∧ S n ⊆ ⋃ q ∈ C, q.1 '' q.2 := by
    let V := fun q : Piece d => interior {y | iteratedFDeriv ℂ n h y = 0 → y ∈ q.1 '' q.2}
    have hall : S n ⊆ ⋃ q ∈ B, V q := by
      rintro x ⟨hx, hz, hd⟩
      obtain ⟨q, hq, han, hm, he⟩ := derivative_zero_chart ho ha hx hz hd
      exact mem_iUnion₂.mpr ⟨q, ⟨hq, han, hm⟩, mem_interior_iff_mem_nhds.mpr he⟩
    obtain ⟨C, hsub, hcount, hcover⟩ :=
      (HereditarilyLindelofSpace.isLindelof (S n)).elim_countable_subcover_image
        (c := V) (fun _ _ => isOpen_interior) hall
    refine ⟨C, hsub, hcount, fun x hx => ?_⟩
    obtain ⟨q, hq, hv⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨q, hq, interior_subset hv hx.2.1⟩
  choose C hsub hcount hcover using aux
  refine ⟨⋃ n, C n, countable_iUnion hcount, ?_, ?_⟩
  · intro q hq
    obtain ⟨n, hnq⟩ := mem_iUnion.mp hq
    exact hsub n hnq
  · rintro x ⟨hx, hz⟩
    obtain ⟨n, h₀, h₁⟩ := exists_derivative_step hc ha hn hx hz
    obtain ⟨q, hq, hmem⟩ := mem_iUnion₂.mp (hcover n ⟨hx, h₀, h₁⟩)
    exact mem_iUnion₂.mpr ⟨q, mem_iUnion.mpr ⟨n, hq⟩, hmem⟩

end ZilberPink.Coordinates
