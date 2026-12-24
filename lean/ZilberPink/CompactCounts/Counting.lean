import ZilberPink.CompactCounts.Cuts
import ZilberPink.HodgeHeight.Uniform
import ZilberPink.Isolation.Atypical
import ZilberPink.PeriodBounds.Surfaces
import ZilberPink.TernaryHeight.Envelopes

/-! # Uniform counting on a compact subset of a marking -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter EndHodge GradingProjector RationalAdvance
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)

private theorem Cuts.Relations.pull {I J : Type} {s q b : ℕ} {w : I → Vec s} {v : J → Vec s}
    (h : Cuts.Relations q b w) (he : ∀ j, ∃ i, w i = v j) : Cuts.Relations q b v := by
  intro D hD
  obtain ⟨p,hp,hd,hv,h⟩ := h D hD
  refine ⟨p,hp,hd,hv,fun j => ?_⟩
  obtain ⟨i,hi⟩ := he j
  rw [← hi]
  exact h i

def FullAt (i y : B.X) (M : Mat (r*r)) : Prop :=
  ∀ hy : y ∈ V.patch i, ∃ P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy)), M = P.val

theorem exists_projectors (i : B.X) : ∃ M : B.X → Mat (r*r), ∀ y, FullAt V i y (M y) := by
  classical
  have hproj (y : B.X) : ∃ M : Mat (r*r), ∀ hy : y ∈ V.patch i,
      ∃ P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy)), M = P.val := by
    by_cases hy : y ∈ V.patch i
    · have h := V.polarized i y hy
      let G := V.markedGroup_rational hy
      obtain ⟨P, _⟩ := exists_projector_lie h (GradingLie.rational_lie G)
        (GradingLie.closed_lie G) (grade_mem_lie _ _ _ h.basis)
      exact ⟨P.val, fun _ => ⟨P, rfl⟩⟩
    exact ⟨0, fun h => (hy h).elim⟩
  choose M hM using hproj
  exact ⟨M,hM⟩

theorem marked_bound {K : Set B.M.Points} (hK : IsCompact K) {i : B.X}
    (hk : ∀ z ∈ K, B.M.value z ∈ V.patch i) {M : B.X → Mat (r*r)} (hM : ∀ y, FullAt V i y (M y))
    (m q b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H ≥ C, ∀ E : Finset B.X,
      (∀ y ∈ E, B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X))) →
      (1 < q → ∀ y ∈ E, BoundedRatios (pack (M y)) (H^m)) →
      Cuts.Relations q b (fun y : E => pack (M y.val)) → (E.card : ℝ) ≤ C*H^(Cuts.cost q) := by
  classical
  obtain ⟨R,_,hb⟩ := compact_height V hK hk

  let S := {y | B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X))}
  let f := fun y => (B.M.point y, M y)
  let D := fun (H : ℝ) (E : Finset B.X) =>
    (1 < q → ∀ y ∈ E, BoundedRatios (pack (M y)) (H^m)) ∧ Cuts.Relations q b (fun y : E => pack (M y.val))
  have hD : ∀ H E A, A ⊆ E → D H E → D H A := fun _ _ _ h hd =>
    ⟨fun hq y hy => hd.1 hq y (h hy), hd.2.pull fun y => ⟨⟨y,h y.property⟩,rfl⟩⟩
  obtain ⟨U, hU, C, hC, hcount⟩ := Cuts.PowerBound.of_ultra (l := 𝓟 S) (e := Cuts.cost q) hD (by
      intro L hL
      let G := L.map f
      have hs : ∀ᶠ y in (L : Filter B.X), y ∈ S := le_principal_iff.mp hL
      have hG : (G : Filter _) ≤ 𝓟 (K ×ˢ Metric.closedBall (0 : Mat (r*r)) R) := by
        apply le_principal_iff.mpr
        refine hs.mono fun y hy => ?_
        obtain ⟨P, he⟩ := hM y (hk _ hy.1)
        have hm : ‖M y‖ ≤ R := he.symm ▸ (hb y hy.1 _ P).1
        exact ⟨hy.1, mem_closedBall_zero_iff.mpr hm⟩
      obtain ⟨⟨z, P₀⟩, hz, hlim⟩ := (hK.prod (isCompact_closedBall _ _)).ultrafilter_le_nhds G hG
      obtain ⟨n, j, T, W, v, w, A, hT, hA, hl⟩ := marked_chart (Y := Y) (G := G) (hk z hz.1) hlim
        (hs.mono fun y hy => ⟨hy.2, hk _ hy.1, hM y (hk _ hy.1)⟩)
      obtain ⟨Q, hQ, c, hc, h⟩ := Cuts.uniform_count hT m q b
      have hh : ∀ᶠ y in (L : Filter B.X), ∃ t ∈ T ∩ Q, A t = y ∧ w t = pack (M y) := hl Q hQ
      refine ⟨_, hh, c, hc, fun H hH E hE hD => ?_⟩
      choose t ht ha hw using fun y : E => hE y.val y.property
      have hinj : Function.Injective (v ∘ t) := fun y z he => Subtype.ext
        ((ha y).symm.trans ((hA _ (ht y).1 _ (ht z).1 he).trans (ha z)))
      have h' := h H hH t Finset.univ (fun y _ => ht y)
        ⟨fun hq y _ => by simpa only [Function.comp_apply, hw y] using hD.1 hq y y.property, hinj.injOn⟩
        (hD.2.pull fun y => ⟨y.val,(hw y.val).symm⟩)
      simpa only [Finset.card_univ, Fintype.card_coe] using h')
  exact ⟨C,hC,fun H hH E he h₁ h₂ => hcount H hH E (fun y hy => hU (he y hy)) ⟨h₁,h₂⟩⟩

/-- Uniform in all complex coefficients of equations for the projector
entries, with no restriction on heights or on the containing surface. -/
theorem uniform_curve_count {K : Set B.M.Points} (hK : IsCompact K) {i : B.X}
    (hk : ∀ z ∈ K, B.M.value z ∈ V.patch i) (b : ℕ) :
    ∃ N : ℕ, ∀ D : Set (Mat (r*r)), Cuts.Relations 1 b (fun P : D => pack P.val) →
      let S := {y | B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X)) ∧
        ∃ (hy : y ∈ V.patch i) (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))),
          P.val ∈ D}
      S.Finite ∧ S.ncard ≤ N := by
  obtain ⟨M,hM⟩ := exists_projectors V i
  obtain ⟨C,hC,hcount⟩ := marked_bound V Y hK hk hM 0 1 b
  refine ⟨⌊C⌋₊,?_⟩
  intro D hD S
  have hP (y : B.X) (hy : y ∈ S) : M y ∈ D := by
    obtain ⟨_,_,hi,P,hp⟩ := hy
    obtain ⟨T,he⟩ := hM y hi
    rw [he,T.unique P (EndHodge.polarized (V.polarized i y hi))]
    exact hp
  have hb (E : Finset B.X) (hE : (E : Set B.X) ⊆ S) : E.card ≤ ⌊C⌋₊ := by
    have h := hcount C le_rfl E (fun _ he => ⟨(hE he).1,(hE he).2.1⟩)
      (fun h => (lt_irrefl 1 h).elim)
      (hD.pull fun y => ⟨⟨M y.val, hP _ (hE y.property)⟩,rfl⟩)
    apply Nat.le_floor
    simpa only [show Cuts.cost 1 = 0 by rfl, pow_zero, mul_one] using h
  have hf : S.Finite := by
    by_contra hn
    obtain ⟨E,hE,he⟩ := Set.Infinite.exists_subset_card_eq hn (⌊C⌋₊+1)
    have hh := hb E hE
    omega
  refine ⟨hf,?_⟩
  rw [ncard_eq_toFinset_card S hf]
  exact hb _ (by simp)

/-- The counting exponent stays fixed as the denominator cutoff is raised
to arbitrarily large powers. -/
theorem local_optimal_count :
    B.M.LocalCount (fun y => point y ∈ optima V.data.e (inside (Y : Set B.X)))
      (fun y => lieDenominator V (point y)) (Cuts.cost ((r*r)*(r*r)) + 1) := by
  classical
  letI := B.M.locallyCompactSpace_points
  intro m i
  have hi : B.M.value ⁻¹' V.patch i ∈ 𝓝 (B.M.point i) :=
    (B.M.eventually_point_iff i _).mpr (V.openPatch _ _ (V.covers i))
  obtain ⟨K, hK, h₀, hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hi)
  have hk : ∀ z ∈ K, B.M.value z ∈ V.patch i := hsub.trans interior_subset
  obtain ⟨R, hR, hb⟩ := compact_height V hK hk
  obtain ⟨M,hM⟩ := exists_projectors V i
  let s := (r*r)*(r*r)
  obtain ⟨C,hC,hcount⟩ := marked_bound V Y hK hk hM (m+1) s 0
  refine ⟨K, mem_interior_iff_mem_nhds.mp h₀, max C R, fun H hH E hE => ?_⟩
  have h₁ := (le_max_left C R).trans hH
  have hpos := zero_le_one.trans (hC.trans h₁)
  have hD : ∀ y∈E, BoundedRatios (pack (M y)) (H^(m+1)) := by
    intro y hy
    obtain ⟨hyK, _, hd⟩ := hE y hy
    obtain ⟨P, he⟩ := hM y (hk _ hyK)
    rw [he, pow_succ']
    exact (hb y hyK _ P).2.mono
      (mul_le_mul ((le_max_right C R).trans hH) hd (Nat.cast_nonneg _) hpos)
  have hh : Cuts.Relations s 0 (fun y : E => pack (M y.val)) := by
    intro J hJ
    exact (hJ.not_ge (by simpa only [s,Fintype.card_fin] using Finset.card_le_univ J)).elim
  rw [pow_succ']
  exact (hcount H h₁ E (fun y hy => ⟨(hE y hy).1, (hE y hy).2.1⟩) (fun _ => hD) hh).trans
    (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hpos _))

/-- Distinct optimal points of bounded least Lie denominator have subpower
growth on every compact subset in the classical topology. -/
theorem compact_optimal_count {K : Set B.M.Points} (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {y | B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X)) ∧
        (lieDenominator V (point y) : ℝ) ≤ H}
      S.Finite ∧ (S.ncard : ℝ) ≤ A * H^ε :=
  (local_optimal_count V Y).subpower K hK ε hε

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Counting optimal and maximal atypical subvarieties

A finite list of sections assigns distinct optimal points on the
sections to the subvarieties. If an entire subvariety lies in the
chosen compact set, so does its assigned point.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set RankSections RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
  {K : Set B.M.Points} {A : Set (Subvariety B.X)}

/-- Count only subvarieties entirely contained in the specified compact set. -/
def contained (K : Set B.M.Points) (A : Set (Subvariety B.X)) :=
  {W ∈ A | ∀ x ∈ (W : Set B.X), B.M.point x ∈ K}

def SubpowerCount {X : Type} (A : Set X) (D : X → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
    let S := {x ∈ A | (D x : ℝ) ≤ H}
    S.Finite ∧ (S.ncard : ℝ) ≤ C * H^ε

private theorem count_sections (hK : IsCompact K) {F : Set (Subvariety B.X)}
    (hF : F.Finite) {f : Subvariety B.X → B.X} (hi : InjOn f A)
    (h : ∀ W ∈ A, ∃ Y T, T ∈ F ∧ Section V Y W T (f W) ∧ f W ∈ optimalPoints V T) :
    SubpowerCount (contained K A) (lieDenominator V) := by
  classical
  letI := hF.fintype
  intro ε hε
  choose C hC hc using fun T : F => compact_optimal_count V T.val hK ε hε
  have hp : 0 ≤ ∑ T, C T := Finset.sum_nonneg fun T _ => (hC T).le
  refine ⟨(∑ T, C T) + 1, by positivity, ?_⟩
  intro H hH S
  let U := fun T : F => {x | B.M.point x ∈ K ∧ x ∈ optimalPoints V T.val ∧
    (lieDenominator V (point x) : ℝ) ≤ H}
  have hu : (⋃ T, U T).Finite := finite_iUnion fun T => (hc T H hH).1
  have hj := hi.mono (show S ⊆ A from fun _ hw => hw.1.1)
  have hs : f '' S ⊆ ⋃ T, U T := by
    rintro x ⟨W, ⟨⟨hw,hk⟩,hd⟩, rfl⟩
    obtain ⟨Y,T,hT,ht,hx⟩ := h W hw
    refine mem_iUnion_of_mem ⟨T,hT⟩ ⟨hk _ ht.cut.mem_member,hx,?_⟩
    rw [denominator_eq_of_same_orbit V (singleton_subset_iff.mpr ht.cut.mem_member) ht.point_rank]
    exact hd
  refine ⟨(hu.subset hs).of_finite_image hj,?_⟩
  have hb := (ncard_le_ncard hs hu).trans (ncard_iUnion_le_of_fintype U)
  rw [hj.ncard_image] at hb
  calc
    (S.ncard : ℝ) ≤ ∑ T, ((U T).ncard : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ T, C T * H^ε := Finset.sum_le_sum fun T _ => (hc T H hH).2
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact le_add_of_nonneg_right zero_le_one

theorem compact_optima (Y : Subvariety B.X) (hK : IsCompact K) :
    SubpowerCount (contained K (optima V.data.e (inside (Y : Set B.X)))) (lieDenominator V) := by
  obtain ⟨F,hF,_,f,hi,h⟩ := sections_exist V Y
  apply count_sections V hK hF (hi.mono (fun _ => relative_of_optimal))
  intro W hw
  obtain ⟨T,hT,h⟩ := h W (relative_of_optimal hw)
  exact ⟨Y,T,hT,h,h.optimal hw⟩

/-- The full proper-map atypical family, including the singular-image test. -/
theorem compact_maximal_atypical {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) (hK : IsCompact K) :
    SubpowerCount (contained K (maximalMembers (BKU.atypical V hg))) (lieDenominator V) := by
  obtain ⟨F,hF,_,f,hi,h⟩ := bku_sections V hg hl hp
  apply count_sections V hK hF hi
  intro W hw
  obtain ⟨Y,_,T,hT,h,hx,_⟩ := h W hw
  exact ⟨Y,T,hT,h,hx⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Polynomial changes of height for compact subvariety counts -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set RationalAdvance
noncomputable section

private theorem subpower_change {X : Type} {D : X → ℕ} {T : Set X}
    (h : SubpowerCount T D) (L : ℝ → Set X) (a b : ℕ)
    (hL : ∀ H : ℝ, 1 ≤ H → ∀ x ∈ L H, x ∈ T ∧ (D x : ℝ) ≤ a * H^b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H → (L H).Finite ∧ ((L H).ncard : ℝ) ≤ c*H^ε := by
  let n := b+1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  let A : ℝ := a+1
  have ha : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let η := ε/n
  obtain ⟨C,hC,h⟩ := h η (div_pos hε hn)
  refine ⟨C*A^η,by positivity,fun H hH => ?_⟩
  obtain ⟨hf,hb⟩ := h (A*H^n) (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hH))
  have hs : L H ⊆ {x ∈ T | (D x : ℝ) ≤ A*H^n} := by
    intro x hx
    obtain ⟨ht,hu⟩ := hL H hH x hx
    exact ⟨ht,hu.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (pow_le_pow_right₀ hH (Nat.le_succ _)) (by positivity) (by positivity))⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    show (n : ℝ) * η = ε by unfold η; field_simp, ← mul_assoc] at hb
  exact ⟨hf.subset hs, (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans hb⟩

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {T : Set (Subvariety B.X)}

theorem SubpowerCount.intrinsic (h : SubpowerCount T (lieDenominator V)) :
    SubpowerCount T V.intrinsicHeight := by
  obtain ⟨a,ha⟩ := lieDenominator_le_intrinsicHeight (B := B) V
  intro ε hε
  refine subpower_change h (fun H => {x ∈ T | (V.intrinsicHeight x : ℝ) ≤ H}) a (9*(r*r)) ?_ hε
  rintro H hH x ⟨ht,hx⟩
  refine ⟨ht,?_⟩
  calc
    _ ≤ (a : ℝ) * (V.intrinsicHeight x : ℝ)^(9*(r*r)) := by exact_mod_cast ha x
    _ ≤ _ := by gcongr

theorem SubpowerCount.discriminant (h : SubpowerCount T (lieDenominator V)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      let U := T ∩ V.boundedDiscriminant ⌊H⌋₊
      U.Finite ∧ (U.ncard : ℝ) ≤ c*H^ε := by
  obtain ⟨a,b,ha⟩ := V.intrinsicHeight_le_discriminant (M := B)
  refine subpower_change h.intrinsic (fun H => T ∩ V.boundedDiscriminant ⌊H⌋₊) a b ?_ hε
  rintro H hH W ⟨ht,x,hx,hg,hb⟩
  have hx' : (V.endDiscriminant x : ℝ) ≤ H := (Nat.cast_le.mpr hb).trans (Nat.floor_le (zero_le_one.trans hH))
  refine ⟨ht,?_⟩
  calc
    _ ≤ (a : ℝ) * (V.endDiscriminant x : ℝ)^b := by exact_mod_cast (ha hx hg).2
    _ ≤ _ := by gcongr

end
end ZilberPink.Coordinates.HorizontalDimension
