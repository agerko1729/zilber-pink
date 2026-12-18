import ZilberPink.PrimeProjectionSection
import Mathlib.RingTheory.Nullstellensatz

/-!
# Generic holomorphic sections of affine projections

The source is any set with prime complex vanishing ideal. Off a proper
polynomial zero set, there is an ambient holomorphic map through each
source point that gives a section on the projected Zariski closure.
The section takes values in the Zariski closure of the source.
-/

noncomputable section

namespace ZilberPink.Elimination

open Filter Set MvPolynomial Coordinates
open scoped Topology

variable {I J : Type} {S : Set (I → ℂ)}

private def aff (S : Set (I → ℂ)) := zeroLocus ℂ (vanishingIdeal ℂ S)

private def projected (S : Set (I → ℂ)) (t : J → I) := (fun x => x ∘ t) '' S

private theorem mem_projected_ideal (t : J → I) (q : MvPolynomial J ℂ) :
    q ∈ vanishingIdeal ℂ (projected S t) ↔ rename t q ∈ vanishingIdeal ℂ S := by
  constructor
  · intro h x hx
    change eval x (rename t q) = 0
    rw [eval_rename]
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    change eval (x ∘ t) q = 0
    rw [← eval_rename]
    exact h x hx

variable [Fintype I]

private def SectionAt [Fintype J] (S : Set (I → ℂ)) (t : J → I) (x : I → ℂ) : Prop :=
  ∃ L : (J → ℂ) → (I → ℂ), AnalyticAt ℂ L (x ∘ t) ∧ L (x ∘ t) = x ∧
    ∀ᶠ y in 𝓝 (x ∘ t), y ∈ aff (projected S t) → L y ∈ aff S ∧ L y ∘ t = y

private theorem section_bijective [Fintype J] (t : J → I) (ht : Function.Bijective t) (x : I → ℂ) :
    SectionAt S t x := by
  let e := Equiv.ofBijective t ht
  let L := fun y : J → ℂ => y ∘ e.symm
  have hl (z : I → ℂ) : L (z ∘ t) = z := funext fun i => congrArg z (e.apply_symm_apply i)
  refine ⟨L, analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mp analyticAt_id (e.symm i)),
    hl x, Eventually.of_forall ?_⟩
  intro y hy
  refine ⟨?_, funext fun j => congrArg y (e.symm_apply_apply j)⟩
  intro q hq
  change eval (y ∘ e.symm) q = 0
  rw [← eval_rename]
  apply hy
  rintro _ ⟨z, hz, rfl⟩
  change eval (z ∘ t) (rename e.symm q) = 0
  rw [eval_rename, show (z ∘ t) ∘ e.symm = z from hl z]
  exact hq z hz

private theorem section_fin (hS : (vanishingIdeal ℂ S).IsPrime)
    {n : ℕ} (t : Fin n → I) (ht : Function.Injective t) :
    ∃ q ∉ vanishingIdeal ℂ S, ∀ x ∈ S, eval x q ≠ 0 → SectionAt S t x := by
  classical
  by_cases ht' : Function.Surjective t
  · exact ⟨1, hS.one_notMem, fun x _ _ => section_bijective t ⟨ht, ht'⟩ x⟩
  have hlt : n < Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_lt_of_injective_not_surjective t ht ht'
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range t := not_forall.mp ht'
  let u : Fin (n + 1) → I := Fin.cons i t
  obtain ⟨q, hq, hlift⟩ := section_fin hS u (Fin.cons_injective_iff.mpr ⟨hi, ht⟩)
  let P := PrimeSpectrum.comap (rename u).toRingHom ⟨vanishingIdeal ℂ S, hS⟩
  have he : PrimeChart.locus P = aff (projected S u) := by
    ext y
    change (∀ p, rename u p ∈ vanishingIdeal ℂ S → eval y p = 0) ↔
      (∀ p ∈ vanishingIdeal ℂ (projected S u), eval y p = 0)
    simp only [mem_projected_ideal]
  have hxP (x : I → ℂ) (hx : x ∈ S) : Fin.cons (x i) (x ∘ t) ∈ PrimeChart.locus P := by
    rw [he, ← Fin.comp_cons]
    exact zeroLocus_vanishingIdeal_le _ ⟨x, hx, rfl⟩
  have hyP {y : Vec n} (hy : y ∈ aff (projected S t)) : y ∈ PrimeChart.locus (PrimeChart.tail P) := by
    intro p hp
    apply hy
    rintro _ ⟨x, hx, rfl⟩
    exact PrimeChart.mem_tail (hxP x hx) _ hp
  obtain ⟨d, hd, hsec⟩ := PrimeChart.generic_section_tail P
  have hd' : rename u d ∉ vanishingIdeal ℂ S := hd
  refine ⟨q * rename u d, hS.mul_notMem hq hd', ?_⟩
  intro x hx hne
  have heq : x ∘ u = Fin.cons (x i) (x ∘ t) := Fin.comp_cons x i t
  rw [map_mul, eval_rename, heq] at hne
  obtain ⟨L, hL, hLx, hLy⟩ := hlift x hx (left_ne_zero_of_mul hne)
  obtain ⟨g, hg, hgx, hgy⟩ := hsec (x i) (x ∘ t) (hxP x hx) (right_ne_zero_of_mul hne)
  let G : Vec n → Vec (n + 1) := fun y => Fin.cons (g y) y
  have ha : AnalyticAt ℂ G (x ∘ t) := by
    apply analyticAt_pi_iff.mpr
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hg
    · exact analyticAt_pi_iff.mp analyticAt_id l
  have hG : G (x ∘ t) = x ∘ u := by simp only [G, hgx, heq]
  refine ⟨L ∘ G, hL.comp_of_eq ha hG, (congrArg L hG).trans hLx, ?_⟩
  rw [← hG] at hLy
  filter_upwards [hgy, ha.continuousAt.eventually hLy] with y hy hxy hmem
  obtain ⟨hm, hs⟩ := hxy (he ▸ hy (hyP hmem))
  exact ⟨hm, funext fun j => congrFun hs j.succ⟩
termination_by Fintype.card I - n
decreasing_by omega

variable [Fintype J]

/-- One polynomial excludes the exceptional source points. No smoothness
or closedness of the source set is assumed. -/
theorem generic_section (hS : (vanishingIdeal ℂ S).IsPrime) (t : J → I) (ht : Function.Injective t) :
    ∃ q ∉ vanishingIdeal ℂ S, ∀ x ∈ S, eval x q ≠ 0 →
      ∃ L : (J → ℂ) → (I → ℂ), AnalyticAt ℂ L (x ∘ t) ∧ L (x ∘ t) = x ∧
        ∀ᶠ y in 𝓝 (x ∘ t), y ∈ zeroLocus ℂ (vanishingIdeal ℂ ((fun x => x ∘ t) '' S)) →
          L y ∈ zeroLocus ℂ (vanishingIdeal ℂ S) ∧ L y ∘ t = y := by
  let e := Fintype.equivFin J
  let u := t ∘ e.symm
  obtain ⟨q, hq, hs⟩ := section_fin hS u (ht.comp e.symm.injective)
  refine ⟨q, hq, ?_⟩
  intro x hx hn
  obtain ⟨L, ha, he, hg⟩ := hs x hx hn
  let K := fun y : J → ℂ => y ∘ e.symm
  have hK : AnalyticAt ℂ K (x ∘ t) := analyticAt_pi_iff.mpr
    (fun i => analyticAt_pi_iff.mp analyticAt_id (e.symm i))
  have hc : K (x ∘ t) = x ∘ u := rfl
  refine ⟨L ∘ K, ha.comp_of_eq hK hc, he, ?_⟩
  rw [← hc] at hg
  filter_upwards [hK.continuousAt.eventually hg] with y hy hy'
  have hm : K y ∈ aff (projected S u) := by
    intro p hp
    change eval (y ∘ e.symm) p = 0
    rw [← eval_rename]
    apply hy'
    rintro _ ⟨z, hz, rfl⟩
    change eval (z ∘ t) (rename e.symm p) = 0
    rw [eval_rename]
    exact hp _ ⟨z, hz, rfl⟩
  obtain ⟨hL, hLu⟩ := hy hm
  refine ⟨hL, funext fun j => ?_⟩
  simpa only [u, K, Function.comp_apply, Equiv.symm_apply_apply] using congrFun hLu (e j)

/-- At a single source point, every projected holomorphic arc germ lifts
through that point to the affine Zariski closure of the source. -/
theorem exists_arc_lift (hS : (vanishingIdeal ℂ S).IsPrime) (t : J → I) (ht : Function.Injective t) :
    ∃ x ∈ S, ∀ f : ℂ → (J → ℂ), AnalyticAt ℂ f 0 → f 0 = x ∘ t →
      (∀ᶠ z in 𝓝 0, f z ∈ zeroLocus ℂ (vanishingIdeal ℂ ((fun x => x ∘ t) '' S))) →
        ∃ g : ℂ → (I → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = x ∧
          ∀ᶠ z in 𝓝 0, g z ∈ zeroLocus ℂ (vanishingIdeal ℂ S) ∧ g z ∘ t = f z := by
  obtain ⟨q, hq, h⟩ := generic_section hS t ht
  have hex : ∃ x ∈ S, eval x q ≠ 0 := by
    by_contra! he
    exact hq he
  obtain ⟨x, hx, hn⟩ := hex
  obtain ⟨L, ha, he, hg⟩ := h x hx hn
  refine ⟨x, hx, fun f hf h₀ hmem => ⟨L ∘ f, ha.comp_of_eq hf h₀, (congrArg L h₀).trans he, ?_⟩⟩
  rw [← h₀] at hg
  filter_upwards [hf.continuousAt.eventually hg, hmem] with z hz hm
  exact hz hm

end ZilberPink.Elimination
