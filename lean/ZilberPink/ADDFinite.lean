import ZilberPink.ADDComparisons
import ZilberPink.ACUCoincidence

/-!
# Singular period finiteness from comparison of logarithmic disks

Comparison is needed in only one integral presentation. The
choice of domain level, singularity test and conclusion are
all in the original quotient.
-/

namespace ZilberPink.Coordinates.Variation

open DomainQuotient PeriodEnds Energy.Hermitian Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ)
    (P : V.IntegralPresentation hs x Γ) (h : LogPair.Rigidity (P.lattice.variation hs) x)

include hl h in
theorem count_of_pair_rigidity {R : ℝ} {f : ℂ → X} (hR : 0 < R)
    (hf : ∀ t ∈ finiteEnd 0 R, M.HolomorphicCurveAt f t)
    (he : Escapes (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    ∃ n, ∀ᶠ t in 𝓝[≠] (0:ℂ), V.periodStabilizerCount hΓ (f t) = n := by
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  have hcount (y : X) : W.periodStabilizerCount hΓ' y = V.periodStabilizerCount hΓ y := by
    have hh := P.acts.stabilizerCount_eq rfl rfl (V.hodgePeriodMap hΓ hs (M.point y))
    rw [P.periodMap_eq] at hh
    exact hh
  obtain ⟨A⟩ := LogPair.exists_integral_branch hs hΓ hl P hR hf he
  let l := 𝓝[≠] (0:ℂ)
  have h' := A.count_eq hs hΓ' P.isometry P.integral (h A.lift A.lift A.ne A.ne)
    (tendsto_fst (f := l) (g := l)) tendsto_snd
  obtain ⟨U,hU,T,hT,hc⟩ := mem_prod_iff.mp h'
  obtain ⟨u,hu⟩ := (show ∀ᶠ y in 𝓝[≠] (0:ℂ), y ∈ T from hT).exists
  refine ⟨V.periodStabilizerCount hΓ (f u),?_⟩
  filter_upwards [hU] with t ht
  rw [← hcount,← hcount]
  exact hc (a := (t,u)) ⟨ht,hu⟩

include hl h in
theorem coincidentEnds_of_pair_rigidity (E : V.PeriodEndCover hs hΓ) : CoincidentEnds E.q := by
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  let q := fun i => W.hodgePeriodMap hΓ' hs ∘ M.point ∘ E.f i
  let J := P.identification.homeo
  have hq (i) : q i = J ∘ E.q i := funext fun t => (P.periodMap_eq hΓ _).symm
  have hv (i) (t : ℂ) (ht : Varies (E.q i) t) : Varies (q i) t := by
    rw [hq]
    exact ht.mono fun _ h => J.injective.ne h
  let l := 𝓝[≠] (0:ℂ)
  have hh : ∀ᶠ z in l ×ˢ l, ∀ i j, Escapes (E.q i) → Escapes (E.q j) →
      Varies (E.q i) z.1 → Varies (E.q j) z.2 → E.q i z.1 = E.q j z.2 →
      map (E.q i) (𝓝 z.1) = map (E.q j) (𝓝 z.2) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hi : Escapes (E.q i)
    swap
    · exact .of_forall fun _ h => (hi h).elim
    by_cases hj : Escapes (E.q j)
    swap
    · exact .of_forall fun _ _ h => (hj h).elim
    obtain ⟨A⟩ := LogPair.exists_integral_branch hs hΓ hl P zero_lt_one (E.holomorphic i) hi
    obtain ⟨B⟩ := LogPair.exists_integral_branch hs hΓ hl P zero_lt_one (E.holomorphic j) hj
    have h' := A.agreement B hs hΓ' P.isometry P.integral (h A.lift B.lift A.ne B.ne)
      (tendsto_fst (f := l) (g := l)) tendsto_snd
    filter_upwards [h'] with z hh _ _ h₁ h₂ he
    have he' : q i z.1 = q j z.2 := by rw [hq,hq,Function.comp_apply,Function.comp_apply,he]
    have hr : map (q i) (𝓝 z.1) = map (q j) (𝓝 z.2) := hh he' (hv i _ h₁) (hv j _ h₂)
    apply map_injective J.injective
    simpa only [hq,map_map] using hr
  obtain ⟨U,hU,T,hT,hc⟩ := mem_prod_iff.mp hh
  refine ⟨U ∩ T,inter_mem hU hT,fun i j hi hj t ht s hs => ?_⟩
  exact hc (a := (t,s)) ⟨ht.2.1,hs.2.2⟩ i j hi hj

include hl h in
theorem finite_singular_of_pair_rigidity (hp : V.data.p (whole X) ≤ 1) :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain x) (whole X))
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite := by
  obtain ⟨E⟩ := V.exists_periodEndCover hs hΓ hl hp
  have hc (i) (hi : Escapes (E.q i)) : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ᶠ s in 𝓝 t,
      V.periodStabilizerCount hΓ (E.f i t) ≤ V.periodStabilizerCount hΓ (E.f i s) := by
    obtain ⟨n,hn⟩ := V.count_of_pair_rigidity hs hΓ hl P h zero_lt_one (E.holomorphic i) hi
    have hh := (eventually_nhdsWithin_iff.mp hn).eventually_nhds
    filter_upwards [hn,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hne h₀
    filter_upwards [hne,eventually_ne_nhds h₀] with s hs h₀
    rw [ht,hs h₀]
  exact (V.finite_singular_iff_coincident_ends hs hΓ hl hp E hc).mpr
    (V.coincidentEnds_of_pair_rigidity hs hΓ hl P h E)

end ZilberPink.Coordinates.Variation
