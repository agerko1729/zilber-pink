import ZilberPink.AffineDensity

/-!
# Upper semicontinuity of the fibers of the finite projection

Every ambient open containing the coordinates of all complex
points of one fiber contains the coordinates of all points of
every sufficiently close fiber.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)]

theorem upper_lift {t : Vec d} {U : Set (Vec n)} (ho : IsOpen U)
    (hu : ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t → g ∘ coords P ∈ U) :
    ∀ᶠ v in 𝓝 t, ∀ g : Coord P →ₐ[ℂ] ℂ, Above g v → g ∘ coords P ∈ U := by
  let f := fun i => minpoly (Pol d) (coords P i)
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (coords P i))
  choose K hK hb using fun i => roots_bounded_near (hm i) t
  let S := univ.pi K
  have hc : IsCompact S := isCompact_univ_pi hK
  let A := fun (v : Vec d) (y : Vec n) =>
    ∀ g : Coord P →ₐ[ℂ] ℂ, Above g v → g ∘ coords P = y → y ∈ U
  have he : ∀ᶠ v in 𝓝 t, ∀ y ∈ S, A v y := by
    apply hc.eventually_forall_of_forall_eventually
    intro y _
    by_cases h : y ∈ locus P
    · obtain ⟨g, hg⟩ := exists_character P h
      by_cases hv : Above g t
      · have hy : y ∈ U := hg ▸ hu g hv
        exact ((continuous_snd.tendsto (t, y)).eventually (ho.mem_nhds hy)).mono fun _ h _ _ _ => h
      · unfold Above at hv
        push Not at hv
        obtain ⟨p, hp⟩ := hv
        obtain ⟨q, hq⟩ := Ideal.Quotient.mkₐ_surjective ℂ P.asIdeal (algebraMap (Pol d) (Coord P) p)
        change coordMap P q = _ at hq
        have hne : MvPolynomial.eval y q - MvPolynomial.eval t p ≠ 0 := by
          rw [← hg, eval_coordMap, hq]
          exact sub_ne_zero.mpr hp
        have hf : Continuous (fun u : Vec d × Vec n => MvPolynomial.eval u.2 q - MvPolynomial.eval u.1 p) :=
          (q.continuous_eval.comp continuous_snd).sub (p.continuous_eval.comp continuous_fst)
        filter_upwards [hf.continuousAt.eventually_ne (x := (t, y)) hne] with u hn k hk hk'
        exfalso
        apply hn
        rw [← hk', eval_coordMap, hq, hk, sub_self]
    · unfold locus at h
      change ¬ (∀ p ∈ P.asIdeal, MvPolynomial.eval y p = 0) at h
      push Not at h
      obtain ⟨p, hp, hne⟩ := h
      have hf : Continuous (fun u : Vec d × Vec n => MvPolynomial.eval u.2 p) :=
        p.continuous_eval.comp continuous_snd
      filter_upwards [hf.continuousAt.eventually_ne (x := (t, y)) hne] with u hn g _ hg
      exact (hn (hg ▸ mem_locus_coords P g p hp)).elim
  filter_upwards [he, eventually_all.mpr hb] with v hv hh g hg
  exact hv _ (fun i _ => hh i _ (hg.root (coords P i))) g hg rfl

end ZilberPink.PrimeChart
