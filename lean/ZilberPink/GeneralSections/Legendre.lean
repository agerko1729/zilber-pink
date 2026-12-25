import ZilberPink.GeneralSections.Dimension
import ZilberPink.GeneralSections.Higher
import ZilberPink.ModularIndices.Strata
import ZilberPink.TupleOrbits

/-!
# Very general sections in powers of the Legendre line

A component retains full moving orbit rank. This makes the generic
orbit rank additive upon adjoining any stationary system.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates LinearDegree FrozenOne TriangleCusp Factors
open ModelObj (origin)
noncomputable section
variable {k d m : ℕ}
local notation "E" => whole (ModelObj.X (power k))

/-- Sections of the Legendre power by `m` very general forms
of degree `d+1`. The stationary summand is chosen after the coefficients. -/
theorem legendre_section (hk : k = m + d) (hd : 0 < d) :
    VeryGeneral fun v : Rows m (origin.power (power k) (d+1)).n =>
      PureSection (power k) d (sectionOfDegree (power k) d v) ∧
      ∀ C ∈ maximalMembers (inside (sectionOfDegree (power k) d v)),
      ∀ T : WeightedVariation (power k).M 1, T.V.data.p E = 0 →
        ((joint k).plus T).V.data.a C = T.V.data.a E + k ∧
        {x ∈ (C : Set (power k).X) | ((joint k).plus T).V.pointOrbitRank x < T.V.data.a E + m}.Finite := by
  let W := joint k
  have ha : W.V.data.a E = k := standard_power_domain origin k
  have hp : W.V.data.p E = k := standard_power_period origin k
  have hn : sdim E = k := (period_dimension E).symm.trans hp
  have hr : W.V.restrictedMonodromyRank E = k := by
    obtain ⟨hl, hu⟩ := W.V.restrictedMonodromyRank_bounds (A := power k) E
    omega
  have hb := movingBound_of_full (B := power k) W d (hr.trans hn.symm).le period_dimension
  apply (high_degree_moving (B := power k) (m := m) W (by omega) hb).mono
  rintro v ⟨hv, hs⟩
  refine ⟨hv, fun C hC T hT => ?_⟩
  have h := (hs C hC).1
  have hc := hv.2.2 C hC
  obtain ⟨ha', hr'⟩ := h.generic hc hd
  let V := (W.plus T).V
  have he : V.data.a C = T.V.data.a E + k := by
    have hl : V.data.p E + T.V.data.a E ≤ V.data.a E :=
      (MovingField.right W T).period_add_orbit_le (power k).smooth hT E
    have heq : V.data.p E = k := (congrFun (ShortPower.period_plus_fixed W T hT) E).trans hp
    have hu : V.data.a E ≤ W.V.data.a E + T.V.data.a E :=
      W.V.directSum_domain_le T.V (W.weight.trans T.weight.symm) E
    have hs₁ := V.stationary_rank_antitone (B := power k) (le_whole C)
    dsimp only at hs₁
    have hs₂ := V.domain_mono (le_whole C)
    have hr₁ := (Variation.plus_monodromy_bounds (B := power k) W T E).1
    rw [T.V.restricted_rank_zero (B := power k) hT, add_zero] at hr₁
    change V.restrictedMonodromyRank E ≤ _ at hr₁
    let P := AnchorSpread.piece (power k) C
    have hr₂ : W.V.restrictedMonodromyRank C ≤ V.restrictedMonodromyRank C :=
      (MovingField.left (WeightedVariation.pullback P.regular W)
        (WeightedVariation.pullback P.regular T)).monodromy_rank_le (Classical.arbitrary P.B.X)
    omega
  obtain ⟨F, hF, hsub⟩ := h.stationary hc hb T hT
  refine ⟨he, hF.subset ?_⟩
  rintro x ⟨hx, hx'⟩
  change V.pointOrbitRank x < _ at hx'
  have he' : V.data.e (point x) < V.data.e C := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, Variation.domain_point,
      (power k).point_dim, he, hc]
    omega
  obtain ⟨y, hy, hey⟩ := hsub ⟨singleton_subset_iff.mpr hx, he'⟩
  have heq := singleton_injective (congrArg (fun Z : Subvariety (power k).X => (Z : Set (power k).X)) hey)
  exact heq ▸ hy

/-- The section is pure of dimension d. On each component, any finite
list of prescribed parameters leaves only finitely many points adding
fewer than m non-CM classes. -/
def ClassSection (k d : ℕ) {m : ℕ} (v : Rows m (origin.power (power k) (d+1)).n) : Prop :=
  PureSection (power k) d (sectionOfDegree (power k) d v) ∧
  ∀ C ∈ maximalMembers (inside (sectionOfDegree (power k) d v)),
  ∀ (l : ℕ) (a : (power l).X),
    {x ∈ (C : Set (power k).X) |
      (parameterClasses (Sum.elim (parameters x) (parameters a))).ncard <
        (parameterClasses (parameters a)).ncard + m}.Finite

/-- After choosing the section, prescribe any finite tuple of complex
Legendre parameters. Only finitely many points on a component add
fewer than `m` new non-CM isogeny classes to that tuple. -/
theorem legendre_section_classes (hk : k = m + d) (hd : 0 < d) :
    VeryGeneral (ClassSection (m := m) k d) := by
  apply (legendre_section hk hd).mono
  rintro v ⟨hv, h⟩
  refine ⟨hv, fun C hC l a => ?_⟩
  let hf := (power k).M.regular_const (power l).M a
  let T := WeightedVariation.pullback hf (joint l)
  have ht : T.V.data.a E = (parameterClasses (parameters a)).ncard := by
    obtain ⟨x, _, hx⟩ := (T.V.domain_isGreatest E).1
    exact hx.symm.trans ((DisjointCusp.ordinary_decomposition l).rank a)
  have hp : T.V.data.p E = 0 := by
    have he : hf.imageClosure E = point a := by
      apply SetLike.coe_injective
      change closure ((fun _ : (power k).X => a) '' univ) = {a}
      simp
    exact ((joint l).V.pullback_period hf (power l).smooth E).trans (he ▸ (joint l).V.period_point a)
  let P : Parameters ((joint k).plus T) (fun x => Sum.elim (parameters x) (parameters a)) := {
    avoids := fun x i => by
      rcases i with i | i
      · exact (DisjointCusp.ordinary_decomposition k).avoids x i
      exact (DisjointCusp.ordinary_decomposition l).avoids a i
    factors := fun x => by
      have he : periods (Sum.elim (parameters x) (parameters a)) =
          Sum.elim (periods (parameters x)) (periods (parameters a)) := by
        funext i
        cases i <;> rfl
      rw [he]
      exact ((DisjointCusp.ordinary_decomposition k).factors x).plus
        ((DisjointCusp.ordinary_decomposition l).factors a) }
  simpa only [ht, P.rank, ←Nat.cast_add, Nat.cast_lt] using (h C hC T hp).2

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Coordinates.LinearDegree

open Set Cardinal MvPolynomial
open private Specialization.extend_pair from ZilberPink.TupleOrbits

/-- A very general property preserved by field automorphisms holds for
every row tuple whose entries are jointly algebraically independent. -/
theorem VeryGeneral.independent {B : ModelObj} {m : ℕ} {P : Rows m B.n → Prop}
    (h : VeryGeneral P) (hs : ∀ (σ : ℂ ≃+* ℂ) v, P v → P (σ ∘ v))
    {v : Rows m B.n} (hi : AlgebraicIndependent ℚ v) : P v := by
  let R := MvPolynomial (Fin m × Fin B.n) ℚ
  letI : Countable R := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  let f : R →+* Pol m B.n := MvPolynomial.map (algebraMap ℚ ℂ)
  have hf : Function.Injective f := MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective
  obtain ⟨w, hw, he⟩ := h.avoid (B := B) ((to_countable {p : R | p ≠ 0}).image f)
    (by rintro _ ⟨p, hp, rfl⟩; simpa only [map_zero] using hf.ne hp)
  let a (x : Rows m B.n) : R →+* ℂ := eval₂Hom (algebraMap ℚ ℂ) x
  have ha : Function.Injective (a w) := by
    intro p q e
    by_contra hn
    apply he _ ⟨p-q, sub_ne_zero.mpr hn, rfl⟩
    rw [show eval w (f (p-q)) = a w (p-q) from eval_map _ _ _, map_sub, e, sub_self]
  obtain ⟨σ, hσ⟩ := Specialization.extend_pair (a w) (a v) ha
    (algebraicIndependent_iff_injective_aeval.mp hi) rfl (mk_complex.symm ▸ aleph0_lt_continuum)
  have e : σ ∘ w = v := funext fun i => by simpa [a, R] using hσ (X i)
  exact e ▸ hs σ w hw

end ZilberPink.Coordinates.LinearDegree

/-!
## Legendre sections with algebraically independent coefficients

Field automorphisms carry the homogeneous equations, components and
non-CM classes to those of the conjugate data. The prescribed fibers
can be conjugated back because the section works for every tuple.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates LinearDegree TriangleCusp Factors AffineLine ModelConjugation
open ModelObj (origin)
noncomputable section

variable {k d m : ℕ} (σ : ℂ ≃+* ℂ)

private def Scaled (B : ModelObj) (x y : B.X) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ B.M.rep y = c • (σ ∘ B.M.rep x)

private theorem scaled_power (B : ModelObj) {n : ℕ} (x y : (origin.power B n).X)
    (h : ∀ i, Scaled σ B (origin.slot B n i x) (origin.slot B n i y)) :
    Scaled σ (origin.power B n) x y := by
  induction n with
  | zero =>
    let M : ProjectiveModel origin.X 1 := origin.M
    have he (z : origin.X) : M.rep z 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := Segre.exists_nonzero (M.nonzero z)
      rwa [Subsingleton.elim i 0] at hi
    have hx := (map_ne_zero σ).mpr (he x)
    refine ⟨M.rep y 0 / σ (M.rep x 0), div_ne_zero (he y) hx, ?_⟩
    change M.rep y = _ • (σ ∘ M.rep x)
    funext i
    rw [Subsingleton.elim i 0]
    exact (div_mul_cancel₀ _ hx).symm
  | succ n ih =>
    obtain ⟨a, ha, he⟩ := ih x.fst y.fst (fun i => h i.succ)
    obtain ⟨b, hb, hf⟩ : Scaled σ B x.snd y.snd := h 0
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    let D := origin.power B n
    change Segre.tensor (D.M.rep y.fst) (B.M.rep y.snd) =
      (a*b) • (σ ∘ Segre.tensor (D.M.rep x.fst) (B.M.rep x.snd))
    rw [he, hf, Segre.tensor_smul]
    exact congrArg ((a*b) • ·) (funext fun _ => (map_mul σ _ _).symm)

private theorem conjugate_tuple (x : (power k).X) :
    ∃ y : (power k).X, parameters y = σ ∘ parameters x ∧ Scaled σ (power k) x y := by
  have hh (i) : σ (parameters x i) ∉ twice := by
    have hx := (DisjointCusp.ordinary_decomposition k).avoids x i
    change parameters x i ∉ twice at hx
    simpa [twice] using hx
  let g (i : Fin k) (_ : (power k).X) : line.X := of _ (hh i)
  let y := (power k).powerMap origin line (fun _ => Classical.arbitrary origin.X) g x
  have he : parameters y = σ ∘ parameters x := by
    funext i
    change coord (origin.slot line k i y) = _
    dsimp only [y]
    rw [ModelObj.slot_powerMap]
    rfl
  refine ⟨y, he, scaled_power σ line x y fun i => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  funext j
  fin_cases j
  · exact (map_one σ).symm
  exact congrFun he i

open private ProjectiveModel.continuous_of_normalizedCoords from ZilberPink.TernaryDescent.Fields in
private theorem tuple_action (n : ℕ) :
    ∃ A : Action (power n) σ, ∀ x, parameters (A.e x) = σ ∘ parameters x := by
  have h (τ : ℂ ≃+* ℂ) :
      ∃ s : (power n).X → (power n).X, Continuous s ∧
        (∀ x, parameters (s x) = τ ∘ parameters x) ∧ ∀ x, Scaled τ (power n) x (s x) := by
    choose s he hs using conjugate_tuple (k := n) τ
    refine ⟨s, ProjectiveModel.continuous_of_normalizedCoords (σ := τ) (power n).M s ?_, he, hs⟩
    intro x
    obtain ⟨c, hc, hx⟩ := hs x
    exact ((power n).M.normalizedCoords_conjugate τ hc hx).symm
  obtain ⟨s, hs, he, hs'⟩ := h σ
  obtain ⟨t, ht, hf, _⟩ := h σ.symm
  have hl (x) : t (s x) = x := parameters_injective (by rw [hf, he]; exact funext fun _ => σ.symm_apply_apply _)
  have hr (x) : s (t x) = x := parameters_injective (by rw [he, hf]; exact funext fun _ => σ.apply_symm_apply _)
  exact ⟨⟨⟨⟨s, t, hl, hr⟩, hs, ht⟩, hs'⟩, he⟩

private theorem section_image {B : ModelObj} (A : Action B σ) (v : Rows m (origin.power B (d+1)).n) :
    sectionOfDegree B d (σ ∘ v) = A.e '' sectionOfDegree B d v := by
  let D := origin.power B (d+1)
  let f := OwnEnvelope.diagonal B (d+1)
  ext y
  obtain ⟨x, rfl⟩ := A.e.surjective y
  rw [A.e.injective.mem_set_image]
  obtain ⟨c, hc, he⟩ := scaled_power σ B (f x) (f (A.e x)) (by
    intro i
    rw [OwnEnvelope.slot_diagonal, OwnEnvelope.slot_diagonal]
    exact A.spec x)
  change (∀ i, ∑ j, σ (v (i, j)) * D.M.rep (f (A.e x)) j = 0) ↔
    ∀ i, ∑ j, v (i, j) * D.M.rep (f x) j = 0
  refine forall_congr' fun i => ?_
  have h : ∑ j, σ (v (i, j)) * D.M.rep (f (A.e x)) j =
      c * σ (∑ j, v (i, j) * D.M.rep (f x) j) := by
    rw [he, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [D, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul, mul_left_comm]
  rw [h, mul_eq_zero, or_iff_right hc, map_eq_zero]

theorem ClassSection.conjugate {v : Rows m (origin.power (power k) (d+1)).n}
    (hv : ClassSection k d v) : ClassSection k d (σ ∘ v) := by
  obtain ⟨A, hA⟩ := tuple_action σ k
  let S := sectionOfDegree (power k) d v
  have h : inside (A.e '' S) = A.var '' inside S := by
    ext Z
    obtain ⟨Y, rfl⟩ := A.var.surjective Z
    rw [A.var.injective.mem_set_image]
    exact image_subset_image_iff A.e.injective
  have he : maximalMembers (inside (A.e '' S)) = A.var '' maximalMembers (inside S) := by
    rw [h]
    exact maximalMembers_image A.var.toOrderEmbedding _
  unfold ClassSection
  rw [section_image σ A v]
  refine ⟨⟨A.e.isClosedMap _ hv.1.1, hv.1.2.1.image _, ?_⟩, ?_⟩
  · rw [he]
    rintro _ ⟨Y, hY, rfl⟩
    exact (A.sdim Y).trans (hv.1.2.2 Y hY)
  rw [he]
  rintro _ ⟨Y, hY, rfl⟩ l a
  obtain ⟨D, hD⟩ := tuple_action σ l
  obtain ⟨b, rfl⟩ := D.e.surjective a
  refine ((hv.2 Y hY l b).image A.e).subset ?_
  rintro y ⟨hy, ht⟩
  obtain ⟨x, rfl⟩ := A.e.surjective y
  refine ⟨x, ⟨(A.mem Y x).mp hy, ?_⟩, rfl⟩
  have hp : Sum.elim (parameters (A.e x)) (parameters (D.e b)) =
      σ ∘ Sum.elim (parameters x) (parameters b) := by
    rw [hA, hD]
    funext i
    cases i <;> rfl
  have hn (i) : Sum.elim (parameters x) (parameters b) i ∉ twice := by
    cases i <;> exact coord_notMem _
  rwa [hp, parameterClasses_conjugate _ hn σ, hD, parameterClasses_conjugate (parameters b) (fun _ => coord_notMem _) σ] at ht

/-- Joint algebraic independence of the entries of all the coefficient
rows over ℚ suffices. The reference tuple is unrestricted. -/
theorem independent_legendre_section (hk : k = m + d) (hd : 0 < d)
    {v : Rows m (origin.power (power k) (d+1)).n} (hi : AlgebraicIndependent ℚ v) :
    ClassSection k d v :=
  VeryGeneral.independent (B := origin.power (power k) (d+1)) (P := ClassSection k d)
    (legendre_section_classes hk hd) (fun τ _ h => ClassSection.conjugate τ h) hi

end
end ZilberPink.Legendre.HeckeExcess.Orbit
