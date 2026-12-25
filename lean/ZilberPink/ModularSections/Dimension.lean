import ZilberPink.ModularSections.Fibers

/-!
# A family of recurrences from separated powers

Every choice of d pivots determines the roots in all k slots.
The separation of the exponents ensures contraction whenever
each matched pivot uses a slot of lower index.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates
noncomputable section

structure Rule (k d : ℕ) where
  exp : Fin k → ℕ
  exp_pos : ∀ i, 0 < exp i
  separated : ∀ i j, j < i → d * exp j < exp i
  coeff : (Fin d ↪ Fin k) → Fin k → Fin d → ℚ

variable {k d : ℕ}

def Rule.Fits (R : Rule k d) (u : Vec k) : Prop :=
  ∃ z : Vec k, (∀ i, u i = z i ^ R.exp i) ∧
    ∀ (p : Fin d ↪ Fin k) i, z i = ∑ a, (R.coeff p i a : ℂ) * z (p a)

structure Schedule (k d : ℕ) where
  pivot : Fin d ↪ Fin k
  partner : Fin d → Option (Fin k)
  down : ∀ i j, partner i = some j → j < pivot i

instance : Finite (Schedule k d) :=
  Finite.of_injective (fun s => (s.pivot, s.partner)) (by
    rintro ⟨p, f, h⟩ ⟨q, g, l⟩ he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl)

def Rule.test (R : Rule k d) (s : Schedule k d) : Recurrence k d where
  pivot := s.pivot
  coeff := R.coeff s.pivot
  exp := R.exp
  exp_pos := R.exp_pos
  partner := s.partner
  gain := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
    have he : ∑ _i : Fin d, (1 / (d:ℝ)) = 1 := by simp [hp.ne']
    refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ ?_) he
    intro i _
    cases h : s.partner i with
    | none => exact div_pos one_pos hp
    | some j =>
      apply (div_lt_div_iff₀ (Nat.cast_pos.mpr (R.exp_pos _)) hp).mpr
      rw [one_mul, mul_comm, ←Nat.cast_mul]
      exact Nat.cast_lt.mpr (R.separated _ _ (s.down i j h))

theorem Rule.Fits.test {R : Rule k d} {u : Vec k} (h : R.Fits u) (s : Schedule k d) :
    (R.test s).Fits u := by
  obtain ⟨z, hu, hz⟩ := h
  exact ⟨z, hu, hz s.pivot⟩

end
end ZilberPink.Legendre.PowerSections

/-!
## Choosing pivot slots in a Legendre power

Leave the first non-CM slot of each isogeny class free.
Use the remaining slots as pivots first. Among d pivots at
most max(0, d+a−k) are then free, for a the point orbit rank.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ModelObj AffineLine Factors TriangleCusp HeckeExcess
open private Orbit.orbit Orbit.orbit_eq Orbit.orbits Orbit.finite_orbits Orbit.card_orbits
  from ZilberPink.ModularOrbits.ConstantFactors
noncomputable section

variable {k d : ℕ}

private theorem choose_pivots (hd : d ≤ k) (T : Finset (Fin k)) :
    ∃ (p : Fin d ↪ Fin k) (F : Finset (Fin k)), F.card ≤ d + T.card - k ∧
      ∀ i, p i ∈ T → p i ∈ F := by
  classical
  by_cases h : d ≤ k - T.card
  · obtain ⟨P, hs, he⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := d) (by simpa [Finset.card_compl] using h)
    refine ⟨(P.orderEmbOfFin he).toEmbedding, ∅, Nat.zero_le _, fun i hi => ?_⟩
    exact (Finset.mem_compl.mp (hs (P.orderEmbOfFin_mem he i)) hi).elim
  obtain ⟨P, hs, he⟩ := Finset.exists_subset_card_eq (s := T) (n := k-d) (by omega)
  have ht : Pᶜ.card = d := by simp only [Finset.card_compl, Fintype.card_fin, he]; omega
  refine ⟨(Pᶜ.orderEmbOfFin ht).toEmbedding, T \ P, ?_, fun i hi => ?_⟩
  · rw [Finset.card_sdiff_of_subset hs, he]; omega
  exact Finset.mem_sdiff.mpr ⟨hi, Finset.mem_compl.mp (Pᶜ.orderEmbOfFin_mem ht i)⟩

private def first (u : Vec k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => u i ∉ exceptional ∧ ∀ j < i, ¬ PeriodMatch (u i) (u j)

private theorem mem_first {u : Vec k} {i : Fin k} :
    i ∈ first u ↔ u i ∉ exceptional ∧ ∀ j < i, ¬ PeriodMatch (u i) (u j) := by
  classical
  simp only [first, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_first (x : (power k).X) :
    ((first (parameters x)).card : ℤ) ≤ (joint k).V.pointOrbitRank x := by
  let u := parameters x
  have hi : InjOn (Orbit.orbit ∘ u) (first u : Set _) := by
    intro i h j h' he
    rcases lt_trichotomy i j with hh | hh | hh
    · exact ((mem_first.mp h').2 i hh (Orbit.orbit_eq.mp he.symm)).elim
    · exact hh
    exact ((mem_first.mp h).2 j hh (Orbit.orbit_eq.mp he)).elim
  have hx : (Orbit.orbit ∘ u) '' (first u : Set _) ⊆ Orbit.orbits u :=
    image_mono (fun _ h => (mem_first.mp h).1)
  have hn := ncard_le_ncard hx (Orbit.finite_orbits u)
  rw [hi.ncard_image, ncard_coe_finset, Orbit.card_orbits] at hn
  rw [rank_ordinary]
  exact Nat.cast_le.mpr hn

theorem choose_schedule (hd : d ≤ k) (x : (power k).X) :
    ∃ (s : Schedule k d) (F : Finset (Fin k)),
      (F.card : ℤ) ≤ max 0 ((d:ℤ) + (joint k).V.pointOrbitRank x - k) ∧
      ∀ a, (s.partner a).elim (parameters x (s.pivot a) ∈ exceptional ∨ s.pivot a ∈ F)
        (fun j => IncidenceCount.relatedJ (Invariants x (s.pivot a)) (Invariants x j)) := by
  classical
  obtain ⟨p, F, hn, hp⟩ := choose_pivots hd (first (parameters x))
  have hs (a : Fin d) : ∃ t : Option (Fin k), (∀ j, t = some j → j < p a) ∧
      t.elim (parameters x (p a) ∈ exceptional ∨ p a ∈ F)
        (fun j => IncidenceCount.relatedJ (Invariants x (p a)) (Invariants x j)) := by
    by_cases h : parameters x (p a) ∈ exceptional ∨ p a ∈ F
    · exact ⟨none, by simp, h⟩
    have hm : ¬ (∀ j < p a, ¬ PeriodMatch (parameters x (p a)) (parameters x j)) :=
      fun he => h (.inr (hp a (mem_first.mpr ⟨fun ht => h (.inl ht), he⟩)))
    push Not at hm
    obtain ⟨j, hj, ht⟩ := hm
    refine ⟨some j, ?_, ?_⟩
    · intro i he
      exact (Option.some.inj he) ▸ hj
    exact (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp ht
  choose f hdown hf using hs
  refine ⟨⟨p, f, hdown⟩, F, ?_, hf⟩
  have := card_first x
  omega

theorem Rule.exists_test (R : Rule k d) (hd : d ≤ k) (x : (power k).X)
    (h : (joint k).V.pointOrbitRank x ≤ (k:ℤ) - d) :
    ∃ s : Schedule k d, (R.test s).Flex (Invariants x) := by
  obtain ⟨s, F, hn, hf⟩ := choose_schedule hd x
  have he : F = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨s, fun i => ?_⟩
  have hi := hf i
  change (s.partner i).elim _ _
  cases hs : s.partner i <;> rw [hs] at hi
  · rcases hi with hi | hi
    · change Invariants x (s.pivot i) ∈ Andre.singular
      rw [Andre.singular_eq]
      exact ⟨_, hi, rfl⟩
    simp [he] at hi
  exact hi

end
end ZilberPink.Legendre.PowerSections

/-!
## Bounding dimension by the free pivots

Choose a generic point for the CM and Hecke tests. Its
relations and determinants persist on the entire member.
Projection onto the free pivots then has finite fibers.
-/

namespace ZilberPink.Legendre.PowerSections
open Set Coordinates ModelObj AffineLine Factors TriangleCusp HeckeExcess DisjointCusp ConjugateCount
open private Orbit.generic_tests from ZilberPink.ModularIndices.Bounds
noncomputable section

variable {k d : ℕ}

theorem finite_preimage {A : Set (Vec k)} (hA : A.Finite) :
    (Invariants ⁻¹' A).Finite := by
  refine (hA.biUnion fun u _ => finite_invariants k (into u)).subset ?_
  exact fun x hx => mem_iUnion₂.mpr ⟨Invariants x, hx, rfl⟩

theorem isolated {Y : Subvariety (power k).X} {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) :
    IsolatedFiber Invariants Y x := by
  let A := Invariants ⁻¹' {Invariants x}
  letI : Finite A := (finite_preimage (finite_singleton _)).to_subtype
  refine ⟨singleton_subset_iff.mpr ⟨hx, rfl⟩, fun W hW hlt => ?_⟩
  obtain ⟨b, hb⟩ := Cover.one_member W.isIrreducible (fun y : A => {y.val})
    (fun _ => isClosed_singleton) (fun y hy => ⟨⟨y, (hW hy).2⟩, rfl⟩)
  have he : x = b.val := hb (hlt.le rfl)
  exact hlt.not_ge (fun _ hy => (hb hy).trans he.symm)

theorem Rule.dimension (R : Rule k d) (hd : d ≤ k) {Y : Subvariety (power k).X}
    (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x)) :
    sdim Y ≤ max 0 ((d:ℤ) + (joint k).V.data.a Y - k) := by
  obtain ⟨x, hx, hcm, hm⟩ := Orbit.generic_tests (Classical.arbitrary (power 0).X) Y
  obtain ⟨s, F, hn, hs⟩ := choose_schedule hd x
  let e := places (F : Set (Fin k))
  let g := projection e
  have he {v w : (power k).X} (hvw : g v = g w) {i : Fin k} (hi : i ∈ F) :
      Invariants v i = Invariants w i := by
    obtain ⟨j, rfl⟩ := Orbit.exists_place (S := (F : Set (Fin k))) hi
    exact (congrFun (project_invariants e v) j).symm.trans
      ((congrFun (congrArg Invariants hvw) j).trans (congrFun (project_invariants e w) j))
  have hu (i : Fin d) : ∃ N : ℕ, ∀ v ∈ (Y : Set (power k).X), ∀ w ∈ (Y : Set (power k).X), g v = g w →
      (s.partner i).elim (Invariants v (s.pivot i) = Invariants w (s.pivot i))
        (fun j => 0 < N ∧ CM.Correspondence N (Invariants v (s.pivot i)) (Invariants v j)) := by
    have hi := hs i
    cases ht : s.partner i <;> rw [ht] at hi
    · refine ⟨0, fun v hv w hw hvw => ?_⟩
      rcases hi with hc | hc
      · have hp := hcm (s.pivot i) (.inl hc)
        exact congrArg jInvariant ((hp v hv).trans (hp w hw).symm)
      exact he hvw hc
    obtain ⟨N, hN, hr⟩ := hi
    exact ⟨N, fun v hv _ _ _ => ⟨hN, hm _ _ _ hN hr hv⟩⟩
  choose N hN using hu
  have hdim := (projection_regular e).dimension_of_finite_fiberIn Y (fun y => by
    rcases ((Y : Set (power k).X) ∩ g ⁻¹' {y}).eq_empty_or_nonempty with hh | ⟨w, hw, hy⟩
    · rw [hh]; exact finite_empty
    refine (finite_preimage ((R.test s).finite_fixed (Invariants w ∘ s.pivot) N)).subset ?_
    exact fun v hv => ⟨(hf v hv.1).test s, fun i => hN i v hv.1 w hw (hv.2.trans hy.symm)⟩)
  have hb := (sdim_strictMono (power (Nat.card ↥(F : Set (Fin k)))).smooth.1).monotone
    (le_whole ((projection_regular e).imageClosure Y))
  rw [hdim, dimension_whole, Nat.card_coe_set_eq, ncard_coe_finset] at hb
  have ha := (joint k).V.domain_isGreatest Y |>.2 ⟨x, hx, rfl⟩
  omega

end
end ZilberPink.Legendre.PowerSections

/-!
## Strict drops on sections given by separated powers

A positive-dimensional member loses at most its codimension
in generic orbit dimension. Every source defect drop is thus
an optimal singleton. At such a point a full choice of pivots
is available without any free coordinates.
-/

namespace ZilberPink.Legendre.PowerSections.Rule
open Set Coordinates ModelObj Factors TriangleCusp HeckeExcess RankSections
noncomputable section

variable {k d : ℕ} (R : Rule k d) {Y : Subvariety (power k).X}

private theorem rank_le (Y : Subvariety (power k).X) : (joint k).V.data.a Y ≤ k :=
  ((joint k).V.domain_mono (le_whole Y)).trans_eq (standard_power_domain origin k)

private theorem slots (hd : sdim Y = d) : d ≤ k := by
  have := (sdim_strictMono (power k).smooth.1).monotone (le_whole Y)
  rw [dimension_whole, hd] at this
  exact Nat.cast_le.mp this

theorem full (hd : sdim Y = d) (hp : 0 < d)
    (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x)) : (joint k).V.data.a Y = k := by
  have := R.dimension (slots hd) hf
  have := rank_le Y
  omega

theorem positive (hd : sdim Y = d) (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x))
    {Z : Subvariety (power k).X} (hz : Z ≤ Y) (hp : 0 < sdim Z) :
    (joint k).V.data.e Y ≤ (joint k).V.data.e Z := by
  have := R.dimension (Y := Z) (slots hd) (fun x hx => hf x (hz hx))
  have := rank_le Y
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim]
  omega

theorem finite_drops (hd : sdim Y = d) (hf : ∀ x ∈ (Y : Set (power k).X), R.Fits (Invariants x)) :
    (locus (excessive (B := power k) (joint k).V Y)).Finite := by
  refine (finite_iUnion fun s : Schedule k d => (R.test s).finite_projection id Y).subset ?_
  intro x hx
  obtain ⟨Z, ⟨hz, he⟩, hxZ⟩ := mem_iUnion₂.mp hx
  have ht {W : Subvariety (power k).X} (hw : W ≤ Y) (hl : point x < W) :
      (joint k).V.data.e Y ≤ (joint k).V.data.e W :=
    R.positive hd hf hw (((power k).point_dim x).symm.trans_lt (sdim_strictMono (power k).smooth.1 hl))
  have hh : point x = Z := (show point x ≤ Z from singleton_subset_iff.mpr hxZ).eq_or_lt.resolve_right
    (fun h => he.not_ge (ht hz h))
  subst Z
  have ho : x ∈ optimalPoints (joint k).V Y := ⟨hz, fun W hw hl => he.trans_le (ht hw hl)⟩
  rw [Variation.source_defect_point, Variation.source_defect_sdim, hd] at he
  have := rank_le Y
  obtain ⟨s, hs⟩ := R.exists_test (slots hd) x (by omega)
  exact mem_iUnion.mpr ⟨s, ho, isolated (hz rfl), (hf x (hz rfl)).test s, hs⟩

end
end ZilberPink.Legendre.PowerSections.Rule
