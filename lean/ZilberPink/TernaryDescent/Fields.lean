import ZilberPink.TernaryDescent.Arithmetic
import ZilberPink.Isolation.Excess

/-!
# Conjugation on quasi-projective coordinate models

Fixing finitely many coefficients preserves the model and gives a
homeomorphism for the Zariski topology. Extra coefficients suffice to
preserve any given closed subset or the graph of a regular map.
-/

namespace ZilberPink.Coordinates
open Set Function
noncomputable section
variable {n : ℕ} {σ : ℂ ≃+* ℂ}

namespace AlgebraicCone
open private eval_conjugate from ZilberPink.FilteredLie.Actions
variable {C : Set (Vec n)}

private theorem parameters (hc : AlgebraicCone C) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ v, σ ∘ v ∈ C ↔ v ∈ C := by
  classical
  obtain ⟨T, he⟩ := hc.1
  obtain ⟨F, hF⟩ := finite_nonzero_tests (Subtype.val : T → MvPolynomial (Fin n) ℂ)
  have hv (v) : v ∈ C ↔ ∀ p ∈ F, MvPolynomial.eval v p.val = 0 := by
    rw [he]
    refine ⟨fun h p _ => h _ p.property, fun h p hp => ?_⟩
    by_contra hn
    obtain ⟨j, hj, hne⟩ := hF v ⟨p, hp⟩ hn
    exact hne (h j hj)
  refine ⟨F.biUnion (fun p => p.val.support.image p.val.coeff), fun σ hσ v => ?_⟩
  rw [hv, hv]
  refine forall₂_congr fun p hp => ?_
  rw [eval_conjugate p.val σ (fun c hc => hσ c (Finset.mem_biUnion.mpr ⟨p, hp, hc⟩)), map_eq_zero]

private theorem conjugate_preimage (hc : AlgebraicCone C) (σ : ℂ ≃+* ℂ) :
    AlgebraicCone {v | σ ∘ v ∈ C} := by
  obtain ⟨T, he⟩ := hc.1
  refine ⟨⟨MvPolynomial.map σ.symm.toRingHom '' T, ?_⟩, fun v hv a ha => ?_⟩
  · ext v
    simp only [he, mem_setOf_eq, forall_mem_image]
    refine forall₂_congr fun p _ => ?_
    have h := MvPolynomial.map_eval σ.symm.toRingHom (σ ∘ v) p
    rw [show σ.symm.toRingHom ∘ (σ ∘ v) = v from funext fun i => σ.symm_apply_apply _] at h
    rw [←h, map_eq_zero σ.symm.toRingHom]
  change σ ∘ (a • v) ∈ C
  rw [show σ ∘ (a • v) = σ a • (σ ∘ v) from funext fun i => map_mul σ _ _]
  exact hc.2 _ hv _ ((map_ne_zero σ).mpr ha)

end AlgebraicCone

namespace ProjectiveModel
open private pivot pivot_ne from ZilberPink.FilteredLie.Curves
variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n)

theorem conjugate_of_normalizedCoords {x y : X}
    (h : σ ∘ M.normalizedCoords x = M.normalizedCoords y) :
    ∃ c : ℂ, c ≠ 0 ∧ M.rep y = c • (σ ∘ M.rep x) := by
  have hn := (map_ne_zero σ).mpr (pivot_ne M x)
  refine ⟨M.rep y (pivot M y) / σ (M.rep x (pivot M x)), div_ne_zero (pivot_ne M y) hn, ?_⟩
  funext i
  have he := congrFun h i
  simp only [normalizedCoords, comp_apply, chart, map_div₀] at he
  simp only [Pi.smul_apply, smul_eq_mul, comp_apply]
  rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm (M.rep y (pivot M y))]
  exact (div_eq_div_iff (pivot_ne M y) hn).mp he.symm

private theorem continuous_of_normalizedCoords (s : X → X)
    (hs : ∀ x, σ ∘ M.normalizedCoords x = M.normalizedCoords (s x)) : Continuous s := by
  apply continuous_iff_isClosed.mpr
  intro T hT
  obtain ⟨C, hC, rfl⟩ := (M.closed_iff T).mp hT
  apply (M.closed_iff _).mpr
  refine ⟨_, hC.conjugate_preimage σ, ?_⟩
  ext x
  obtain ⟨c, hc, he⟩ := M.conjugate_of_normalizedCoords (hs x)
  change M.rep (s x) ∈ C ↔ σ ∘ M.rep x ∈ C
  rw [he, hC.nonzero_smul_iff _ hc]

private theorem parameters_mem {T : Set X} (hT : IsClosed T) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∀ x y (c : ℂ), c ≠ 0 →
      M.rep y = c • (σ ∘ M.rep x) → (y ∈ T ↔ x ∈ T) := by
  obtain ⟨C, hC, rfl⟩ := (M.closed_iff T).mp hT
  obtain ⟨S, hS⟩ := hC.parameters
  refine ⟨S, fun σ hσ x y c hc he => ?_⟩
  rw [mem_preimage, mem_preimage, he, hC.nonzero_smul_iff _ hc, hS σ hσ]

end ProjectiveModel

namespace ModelObj

/-- Conjugation in the given projective embedding. The topology here
is Zariski, with no continuity claim for the classical topology. -/
def FieldAction (A : ModelObj) (σ : ℂ ≃+* ℂ) (s : A.X ≃ₜ A.X) : Prop :=
  ∀ x, σ ∘ A.M.normalizedCoords x = A.M.normalizedCoords (s x)

variable {A : ModelObj} {s : A.X ≃ₜ A.X}

theorem FieldAction.symm (h : A.FieldAction σ s) : A.FieldAction σ.symm s.symm := by
  intro x
  have he := h (s.symm x)
  rw [s.apply_symm_apply] at he
  rw [←he]
  exact funext fun _ => σ.symm_apply_apply _

theorem FieldAction.rep (h : A.FieldAction σ s) (x : A.X) :
    ∃ c : ℂ, c ≠ 0 ∧ A.M.rep (s x) = c • (σ ∘ A.M.rep x) :=
  A.M.conjugate_of_normalizedCoords (h x)

theorem FieldAction.chart (h : A.FieldAction σ s) (j : Fin A.n) (x : A.X) :
    σ ∘ A.M.chart j x = A.M.chart j (s x) := by
  obtain ⟨c, hc, he⟩ := h.rep x
  funext i
  simp only [ProjectiveModel.chart, comp_apply, he, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc, map_div₀]

theorem FieldAction.affine {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {t : (AffinePrincipal.obj p hp).X ≃ₜ (AffinePrincipal.obj p hp).X}
    (h : (AffinePrincipal.obj p hp).FieldAction σ t) (x : (AffinePrincipal.obj p hp).X) :
    σ ∘ Descent.coord x = Descent.coord (t x) :=
  funext fun i => congrFun (h.chart (0 : Fin (d+1)) x) i.succ

variable (A)

theorem parameters_action :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∃ s, A.FieldAction σ s := by
  classical
  obtain ⟨C, D, hC, hD, he⟩ := A.M.locallyClosed
  obtain ⟨U, hU⟩ := hC.parameters
  obtain ⟨V, hV⟩ := hD.parameters
  have h (σ : ℂ ≃+* ℂ) (hs : ∀ c ∈ U ∪ V, σ c = c) (x : A.X) :
      ∃ y, σ ∘ A.M.normalizedCoords x = A.M.normalizedCoords y := by
    have hn : σ ∘ A.M.rep x ≠ 0 := by
      obtain ⟨i, hi⟩ := Segre.exists_nonzero (A.M.nonzero x)
      exact fun h => (map_ne_zero σ).mpr hi (congrFun h i)
    have hx := (he _ (A.M.nonzero x)).mpr ⟨x,1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨y, c, hc, hy⟩ := (he _ hn).mp
      ⟨(hU σ (fun c hc => hs c (Finset.mem_union_left _ hc)) _).mpr hx.1,
       mt (hV σ (fun c hc => hs c (Finset.mem_union_right _ hc)) _).mp hx.2⟩
    exact ⟨y, (A.M.normalizedCoords_conjugate σ (inv_ne_zero hc)
      (by rw [hy, smul_smul, inv_mul_cancel₀ hc, one_smul])).symm⟩
  refine ⟨U ∪ V, fun σ hσ => ?_⟩
  choose s hs using h σ hσ
  choose t ht using h σ.symm (fun c hc => σ.injective ((σ.apply_symm_apply c).trans (hσ c hc).symm))
  have hl (x) : t (s x) = x := by
    apply A.M.normalizedCoords_injective
    rw [←ht, ←hs]
    exact funext fun _ => σ.symm_apply_apply _
  have hr (x) : s (t x) = x := by
    apply A.M.normalizedCoords_injective
    rw [←hs, ←ht]
    exact funext fun _ => σ.apply_symm_apply _
  exact ⟨⟨⟨s, t, hl, hr⟩, A.M.continuous_of_normalizedCoords s hs, A.M.continuous_of_normalizedCoords t ht⟩, hs⟩

theorem parameters_closed {C : Set A.X} (hC : IsClosed C) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ s, A.FieldAction σ s → s '' C = C := by
  obtain ⟨S, hS⟩ := A.M.parameters_mem hC
  refine ⟨S, fun σ hσ s hs => ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := s.surjective y
  obtain ⟨c, hc, he⟩ := hs.rep x
  rw [s.injective.mem_set_image, hS σ hσ x (s x) c hc he]

/-- Only the equations of the graph are needed once the two actions exist. -/
theorem parameters_map (B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ s t, A.FieldAction σ s → B.FieldAction σ t → ∀ x, f (s x) = t (f x) := by
  obtain ⟨S, hS⟩ := (A.M.segre B.M).parameters_mem hf.isClosedEmbedding_graph.isClosed_range
  refine ⟨S, fun σ hσ s t hs ht x => ?_⟩
  obtain ⟨a, ha, he⟩ := hs.rep x
  obtain ⟨b, hb, he'⟩ := ht.rep (f x)
  have hp : (A.M.segre B.M).rep ⟨s x, t (f x)⟩ = (a*b) • (σ ∘ (A.M.segre B.M).rep ⟨x, f x⟩) := by
    refine Segre.ext fun i j => ?_
    simp only [Pi.smul_apply, smul_eq_mul, comp_apply, ProjectiveModel.segre_rep_index, he, he', map_mul]
    ring
  obtain ⟨y, hy⟩ := (hS σ hσ _ _ _ (mul_ne_zero ha hb) hp).mpr ⟨x, rfl⟩
  exact (congrArg f (congrArg ProjectiveModel.Product.fst hy)).symm.trans (congrArg ProjectiveModel.Product.snd hy)

end ModelObj
end
end ZilberPink.Coordinates

/-!
## Homogeneous equations from countably many conjugates

Suppose the automorphisms fixing finitely many complex parameters act on
a projective model and move a closed subset in a countable family.
Its equations in the original coordinates can then be taken over a finite
extension of the field generated by the parameters. No simultaneous choice
of extension for different closed subsets is asserted.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set MvPolynomial
open private preserving from ZilberPink.FilteredLie.Actions
open private pivot pivot_ne from ZilberPink.FilteredLie.Curves
open private countable_of_factors from ZilberPink.ADCCountable
noncomputable section

def CountableConjugates (A : ModelObj) (S : Finset ℂ) (Y : Set A.X) : Prop :=
  ∃ C : Set (Set A.X), C.Countable ∧ ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
    ∃ s : A.X ≃ₜ A.X, (∀ x, σ ∘ A.M.normalizedCoords x = A.M.normalizedCoords (s x)) ∧ s '' Y ∈ C

namespace CountableConjugates
variable {A : ModelObj} {S : Finset ℂ} {Y : Set A.X}

theorem mono (h : A.CountableConjugates S Y) {T : Finset ℂ} (hST : S ⊆ T) :
    A.CountableConjugates T Y := by
  obtain ⟨C, hC, H⟩ := h
  exact ⟨C, hC, fun σ hσ => H σ (fun c hc => hσ c (hST hc))⟩

/-- The orbit of a scalar fixed by the stabilizer factors through the
orbit of the subset. -/
private theorem algebraic (h : A.CountableConjugates S Y)
    (K : IntermediateField ℚ ℂ) (hK : ∀ c ∈ S, c ∈ K) {a : ℂ}
    (hf : ∀ σ ∈ preserving (A.M.normalizedCoords '' Y), σ a = a) : IsAlgebraic K a := by
  obtain ⟨C, hC, H⟩ := h
  let G := {σ : ℂ ≃+* ℂ // ∀ c ∈ K, σ c = c}
  choose s hs hw using fun σ : G => H σ.val (fun c hc => σ.property c (hK c hc))
  let g (σ : G) := s σ '' Y
  have hc : (range g).Countable := hC.mono (range_subset_iff.mpr hw)
  have hh (σ : G) (v : Vec A.n) :
      σ.val ∘ v ∈ A.M.normalizedCoords '' g σ ↔ v ∈ A.M.normalizedCoords '' Y := by
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      exact ⟨x, hx, funext fun i => σ.val.injective (congrFun ((hs σ x).trans he) i)⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨s σ x, ⟨x, hx, rfl⟩, (hs σ x).symm⟩
  have hl : (range (fun σ : G => σ.val a)).Countable := by
    apply countable_of_factors _ g hc
    intro σ τ he
    have hb : τ.val.symm * σ.val ∈ preserving (A.M.normalizedCoords '' Y) := by
      intro v
      have hv : τ.val ∘ ((τ.val.symm * σ.val) ∘ v) = σ.val ∘ v :=
        funext fun _ => τ.val.apply_symm_apply _
      rw [← hh τ, hv, ← he, hh]
    exact τ.val.symm.injective ((hf _ hb).trans (τ.val.symm_apply_apply a).symm)
  apply algebraic_of_countable_relative_orbit K
  exact hl.mono (by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨⟨σ, hσ⟩, rfl⟩)

theorem point {x : A.X} (h : A.CountableConjugates S {x})
    (K : IntermediateField ℚ ℂ) (hK : ∀ c ∈ S, c ∈ K) (i : Fin A.n) :
    IsAlgebraic K (A.M.normalizedCoords x i) := by
  apply h.algebraic K hK
  intro σ hs
  obtain ⟨_, rfl, he⟩ := (hs (A.M.normalizedCoords x)).mpr ⟨x, rfl, rfl⟩
  exact (congrFun he i).symm

private theorem normalized (x : A.X) :
    ∃ t : ℂ, t ≠ 0 ∧ A.M.normalizedCoords x = t • A.M.rep x := by
  refine ⟨(A.M.rep x (pivot A.M x))⁻¹, inv_ne_zero (pivot_ne A.M x), ?_⟩
  funext i
  exact div_eq_inv_mul _ _

/-- Work on the cone, including scalar zero, so every homogeneous
component of a separating polynomial still vanishes on the subset. -/
private theorem separator {x : A.X} (hY : IsClosed Y) (hx : x ∉ Y) :
    ∃ (q : PrimeChart.Pol A.n) (d : ℕ), q.IsHomogeneous d ∧
      RiemannCover.FixedPoly (preserving (A.M.normalizedCoords '' Y)) q ∧
      (∀ y ∈ Y, eval (A.M.rep y) q = 0) ∧ eval (A.M.rep x) q ≠ 0 := by
  let Z := {v : Vec A.n | ∃ y ∈ Y, ∃ c : ℂ, v = c • A.M.normalizedCoords y}
  let B := preserving (A.M.normalizedCoords '' Y)
  have inv : ∀ σ ∈ B, ∀ v ∈ Z, σ ∘ v ∈ Z := by
    rintro σ hs _ ⟨y, hy, c, rfl⟩
    obtain ⟨w, hw, he⟩ := (hs _).mpr ⟨y, hy, rfl⟩
    refine ⟨w, hw, σ c, ?_⟩
    rw [he]
    exact funext fun _ => map_mul σ _ _
  obtain ⟨f, n, hf, hz, hn⟩ := A.M.exists_homogeneous_separator hY hx
  have he : ∀ v ∈ Z, eval v f = 0 := by
    rintro _ ⟨y, hy, c, rfl⟩
    obtain ⟨t, _, ht⟩ := normalized y
    rw [ht, smul_smul, Chow.eval_smul_of_homogeneous hf, hz y hy, mul_zero]
  obtain ⟨p, hp, hw, hne⟩ := RiemannCover.fixed_separator B inv he hn
  obtain ⟨d, hd⟩ : ∃ d, eval (A.M.rep x) (homogeneousComponent d p) ≠ 0 := by
    by_contra! h
    apply hne
    simpa only [one_smul] using (Chow.line_eq_zero_iff p (A.M.rep x)).mpr h 1
  refine ⟨_, d, homogeneousComponent_isHomogeneous d p, ?_, ?_, hd⟩
  · intro σ hs
    ext m
    rw [coeff_map, coeff_homogeneousComponent]
    split_ifs
    · have h := congrArg (coeff m) (hp σ hs)
      rwa [coeff_map] at h
    exact map_zero _
  intro y hy
  apply (Chow.line_eq_zero_iff p (A.M.rep y)).mp _ d
  intro c
  obtain ⟨t, ht, he⟩ := normalized y
  apply hw
  exact ⟨y, hy, c/t, by rw [he, smul_smul, div_mul_cancel₀ c ht]⟩

/-- The same finite list of homogeneous equations works over every
subfield containing the parameters, after adjoining algebraic coefficients.
The zero set is taken relative to the model. -/
theorem equations (h : A.CountableConjugates S Y) (hY : IsClosed Y) :
    ∃ F : Finset (PrimeChart.Pol A.n), (∀ q ∈ F, ∃ d, q.IsHomogeneous d) ∧
      (∀ x, x ∈ Y ↔ ∀ q ∈ F, eval (A.M.rep x) q = 0) ∧
      ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
        ∀ q ∈ F, ∀ m, IsAlgebraic K (coeff m q) := by
  let B := preserving (A.M.normalizedCoords '' Y)
  let E := {q : PrimeChart.Pol A.n | (∃ d, q.IsHomogeneous d) ∧
    RiemannCover.FixedPoly B q ∧ ∀ y ∈ Y, eval (A.M.rep y) q = 0}
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  refine ⟨F, fun _ hq => (hFE hq).1, fun x => ⟨fun hx q hq => (hFE hq).2.2 x hx, fun hx => ?_⟩, ?_⟩
  · have hv : E ⊆ RingHom.ker (eval (A.M.rep x)) := by
      rw [← Submodule.span_le, hF, Submodule.span_le]
      exact hx
    by_contra hn
    obtain ⟨q, d, hd, hp, hz, he⟩ := separator hY hn
    exact he (hv ⟨⟨d, hd⟩, hp, hz⟩)
  intro K hK q hq m
  apply h.algebraic K hK
  intro σ hs
  have he := congrArg (coeff m) ((hFE hq).2.1 σ hs)
  rwa [coeff_map] at he

end CountableConjugates
end
end ZilberPink.Coordinates.ModelObj

/-!
## Fields of definition for relative optima

A single parameter set for the special subvarieties also works for the
source and period optima after adjoining parameters for the closed input.
It suffices to control the conjugates of each special subvariety. They
need not be special. No bound on extension degrees follows.
-/

namespace ZilberPink.Coordinates
open Set
noncomputable section
variable {A : ModelObj} {S T : Finset ℂ} {D E : Set A.X} {Y : Subvariety A.X}

namespace ModelObj.CountableConjugates

private theorem image_component (s : A.X ≃ₜ A.X) (hY : Y ∈ maximalMembers (inside D)) :
    subvarietyAction s Y ∈ maximalMembers (inside (s '' D)) := by
  let g := subvarietyAction s
  have he (Z : Subvariety A.X) : g Z ∈ inside (s '' D) ↔ Z ∈ inside D :=
    image_subset_image_iff s.injective
  refine ⟨(he Y).mpr hY.1, ?_⟩
  intro Z hZ hlt
  obtain ⟨Z, rfl⟩ := g.surjective Z
  exact hY.2 Z ((he Z).mp hZ) (g.lt_iff_lt.mp hlt)

theorem component (h : A.CountableConjugates S E) (hE : IsClosed E)
    (hY : Y ∈ maximalMembers (inside E)) : A.CountableConjugates S (Y : Set A.X) := by
  letI := A.M.noetherian
  obtain ⟨C, hC, H⟩ := h
  let C' := {Z ∈ C | IsClosed Z}
  let P := ⋃ Z ∈ C', maximalMembers (inside Z)
  have hc : C'.Countable := hC.mono fun _ h => h.1
  have hp : P.Countable := hc.biUnion fun _ h => (finite_maximalMembers_inside h.2).countable
  let f := fun Z : Subvariety A.X => (Z : Set A.X)
  refine ⟨f '' P, hp.image f, fun σ hσ => ?_⟩
  obtain ⟨s, hs, he⟩ := H σ hσ
  refine ⟨s, hs, subvarietyAction s Y, ?_, rfl⟩
  exact mem_iUnion₂.mpr ⟨s '' E, ⟨he, s.isClosedMap E hE⟩, image_component s hY⟩

/-- Parameters for the fixed input work for every closed subset
and every component of its intersection with that input. -/
theorem inter_component (h : A.CountableConjugates S E) (hE : IsClosed E) (hD : IsClosed D)
    (hT : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ T, σ c = c) → ∀ s, A.FieldAction σ s → s '' D = D)
    (hY : Y ∈ maximalMembers (inside (D ∩ E))) : A.CountableConjugates (S ∪ T) (Y : Set A.X) := by
  apply component _ (hD.inter hE) hY
  obtain ⟨C, hC, H⟩ := h.mono (Finset.subset_union_left : S ⊆ S ∪ T)
  refine ⟨(fun Z => D ∩ Z) '' C, hC.image _, fun σ hσ => ?_⟩
  obtain ⟨s, hs, he⟩ := H σ hσ
  refine ⟨s, hs, s '' E, he, ?_⟩
  rw [image_inter s.injective, hT σ (fun _ hc => hσ _ (Finset.mem_union_right S hc)) s hs]

end ModelObj.CountableConjugates

namespace Variation
variable {r : ℕ} (V : Variation A.M r)

/-- One field generated by finitely many complex parameters has the
countable-conjugate property for each special subvariety. -/
def CommonField : Prop :=
  ∃ S : Finset ℂ, ∀ Y ∈ V.data.special, A.CountableConjugates S (Y : Set A.X)

theorem optima_conjugates (hV : ∀ Z ∈ V.data.special, A.CountableConjugates S (Z : Set A.X))
    (hD : IsClosed D)
    (hT : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ T, σ c = c) → ∀ s, A.FieldAction σ s → s '' D = D)
    (hY : Y ∈ optima V.data.e (inside D)) : A.CountableConjugates (S ∪ T) (Y : Set A.X) := by
  obtain ⟨Z, hZ, _, hm⟩ := V.optimum_component_smooth A.smooth hY
  exact (hV Z hZ).inter_component Z.isClosed hD hT hm

variable {V}

theorem CommonField.optima (h : V.CommonField (A := A)) :
    ∃ S : Finset ℂ, ∀ D : Set A.X, IsClosed D → ∃ T : Finset ℂ,
      ∀ Y ∈ optima V.data.e (inside D) ∪ optima V.data.δ (inside D),
        A.CountableConjugates (S ∪ T) (Y : Set A.X) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun D hD => ?_⟩
  obtain ⟨T, hT⟩ := A.parameters_closed hD
  refine ⟨T, fun Y hY => V.optima_conjugates hS hD hT ?_⟩
  exact hY.elim id (fun hy => CodimensionTest.period_optima_subset (A := A) V D hy)

end Variation
end
end ZilberPink.Coordinates

/-!
## Conjugates on a projection domain

The original ranks need not be invariant. It suffices to send a
special subvariety to a special subvariety for one of finitely
many auxiliary variations on the same domain.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection
open Set Fuchsian.SpinSquare.Dimension SpinProduct Descent
noncomputable section
variable {A : ModelObj} {d r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z} (F : A.M.CoverProjection d)

private theorem fixes_field (σ : ℂ ≃+* ℂ) {S : Set ℂ} (h : ∀ c ∈ S, σ c = c) :
    ∀ c ∈ IntermediateField.adjoin ℚ S, σ c = c := by
  intro c hc
  refine IntermediateField.adjoin_induction ℚ (p := fun t _ => σ t = t) h ?_ ?_ ?_ ?_ hc
  · exact fun a => map_ratCast σ a
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  intro a b _ _ ha hb
  rw [map_mul, ha, hb]

theorem special_parameters (h : TernaryIdeals (A := A) D) :
    ∃ S : Finset ℂ, ∀ Y : Subvariety F.sourceModel.X, Y ∈ (V.pullback F.sourcePiece.regular).data.special →
      F.sourceModel.CountableConjugates S (Y : Set F.sourceModel.X) := by
  classical
  let B := F.sourceModel
  let T := F.targetModel
  let U := V.pullback F.sourcePiece.regular
  obtain ⟨n, W, b, E, C, ht, _, hC⟩ := F.ternary_frozen_family h univ
  let R (c : T.X) := (E.moving.variation.frozenPair c).pullback F.project_regular
  obtain ⟨P, hP⟩ := B.parameters_action
  obtain ⟨Q, hQ⟩ := T.parameters_action
  obtain ⟨L, hL⟩ := B.parameters_map T F.project_regular
  obtain ⟨G, hG⟩ := frozen_ranks (full_moving ht)
  let H := C.biUnion (fun c => Finset.univ.image (coord c))
  refine ⟨P ∪ Q ∪ L ∪ G ∪ H, fun Y hY => ?_⟩
  obtain ⟨x, hx⟩ := Y.isIrreducible.1
  obtain ⟨c, hc, hh⟩ := hC x (mem_univ x)
  have hy : Y ∈ (R c).data.special := by
    intro Z hz he
    have hu := U.domain_lt_of_special_smooth B.smooth hY hz
    have hv := (R c).domain_eq_smooth B.smooth hz.le he.symm
    have hl : U.data.a Z - U.data.a Y ≤ (R c).data.a Z - (R c).data.a Y := hh Y Z hx hz.le
    omega
  have hR := (R c).countable_special_smooth B.smooth ((R c).closedTransported B.smooth)
  refine ⟨_, hR.image (fun Z => (Z : Set B.X)), fun σ hσ => ?_⟩
  obtain ⟨s, hs⟩ := hP σ (fun a ha => hσ a (by simp [ha]))
  obtain ⟨t, ht⟩ := hQ σ (fun a ha => hσ a (by simp [ha]))
  have he := hL σ (fun a ha => hσ a (by simp [ha])) s t hs ht
  have hfix : σ ∘ coord c = coord c := funext fun i => hσ _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
  have hu (x : B.X) : (R c).pointOrbitRank (s x) = (R c).pointOrbitRank x := by
    unfold R
    rw [Variation.pullback_pointOrbitRank, Variation.pullback_pointOrbitRank, he]
    exact (hG (IntermediateField.adjoin ℚ (G : Set ℂ)) (fun a ha => IntermediateField.subset_adjoin ℚ _ ha)
      σ (fixes_field σ (fun a ha => hσ a (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))) (F.project x) (t (F.project x)) c c
      (ht.affine (F.project x)) hfix).symm
  exact ⟨s, hs, subvarietyAction s Y, (R c).special_of_rank_preserving B.smooth s hu hy, rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-!
## A field for all special subvarieties, including the fixed part

On a stratum admitting a finite projection, every special contained
in its closure and meeting the stratum lifts to a special of the
restricted variation. Work on the complement by Noetherian induction.
-/

namespace ZilberPink.Coordinates
open Set TopologicalSpace
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {Y : Subvariety A.X}

theorem ModelObj.CountableConjugates.image_parameters {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) :
    ∃ T : Finset ℂ, ∀ S : Finset ℂ, ∀ Z : Subvariety B.X, B.CountableConjugates S (Z : Set B.X) →
      A.CountableConjugates (S ∪ T) (hf.imageClosure Z : Set A.X) := by
  classical
  obtain ⟨P, hP⟩ := A.parameters_action
  obtain ⟨Q, hQ⟩ := B.parameters_map A hf
  refine ⟨P ∪ Q, fun S Z h => ?_⟩
  obtain ⟨C, hC, h⟩ := h
  refine ⟨_, hC.image (fun T => closure (f '' T)), fun σ hσ => ?_⟩
  obtain ⟨s, hs, hz⟩ := h σ (fun c hc => hσ c (by simp [hc]))
  obtain ⟨t, ht⟩ := hP σ (fun c hc => hσ c (by simp [hc]))
  have he := hQ σ (fun c hc => hσ c (by simp [hc])) s t hs ht
  exact ⟨t, ht, _, hz, congrArg (fun W : Subvariety A.X => (W : Set A.X))
    (hf.imageClosure_action s t (fun x => (he x).symm) Z)⟩

private theorem special_lift (P : SmoothPiece A Y) {Z : Subvariety A.X}
    (hZ : Z ∈ V.data.special) (hle : Z ≤ Y) {x : P.B.X} (hx : P.val x ∈ (Z : Set A.X)) :
    ∃ W ∈ (V.pullback P.regular).data.special, P.regular.imageClosure W = Z := by
  obtain ⟨W, hW, _⟩ := OrbitLoss.lift_on_piece P hle hx
  obtain ⟨T, hT, hWT, he⟩ := (V.pullback P.regular).exists_special_above P.B.smooth.1 W
  have hl : Z ≤ P.regular.imageClosure T := by
    rw [←hW]
    exact closure_mono (image_mono hWT)
  refine ⟨T, hT, (hl.eq_or_lt.resolve_right fun h => hZ _ h ?_).symm⟩
  rw [←hW, ←(V.pullback_ranks P.regular A.smooth T).1, ←(V.pullback_ranks P.regular A.smooth W).1]
  exact he

namespace SpinProduct.HasTernaryIdeals

private theorem on_piece (h : HasTernaryIdeals (B := A) V) (Y : Subvariety A.X) :
    ∃ P : SmoothPiece A Y, (V.pullback P.regular).CommonField (A := P.B) := by
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  obtain ⟨d, ⟨F⟩⟩ := P.B.M.exists_coverProjection
  let Q := P.refineOpen F.sourcePiece
  obtain ⟨_, D, ht⟩ := h.pullback P.regular
  refine ⟨Q, ?_⟩
  have hc : ((V.pullback P.regular).pullback F.sourcePiece.regular).CommonField (A := F.sourceModel) :=
    F.special_parameters ht
  have he : (V.pullback P.regular).pullback F.sourcePiece.regular = V.pullback Q.regular :=
    V.pullback_comp_eq P.regular F.sourcePiece.regular Q.regular rfl
  exact (congrArg (Variation.CommonField (A := F.sourceModel)) he).mp hc

/-- The field may contain transcendental parameters. There is no
hypothesis on the fixed part, the base field or the period map. -/
theorem common_field (h : HasTernaryIdeals (B := A) V) : V.CommonField (A := A) := by
  classical
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) := StrictMono.wellFoundedLT
    (f := fun Z : Subvariety A.X => (⟨Z, Z.isClosed⟩ : Closeds A.X)) (fun _ _ hz => hz)
  suffices aux : ∀ Y : Subvariety A.X, ∃ S : Finset ℂ, ∀ Z ≤ Y, Z ∈ V.data.special →
      A.CountableConjugates S (Z : Set A.X) by
    obtain ⟨S, hS⟩ := aux (whole A.X)
    exact ⟨S, fun Z => hS Z (le_whole Z)⟩
  intro Y
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
    obtain ⟨P, S, hS⟩ := on_piece h Y
    obtain ⟨T, hT⟩ := ModelObj.CountableConjugates.image_parameters P.regular
    let C := (Y : Set A.X) ∩ P.Uᶜ
    let J := maximalMembers (inside C)
    letI : Fintype J := (finite_maximalMembers_inside (Y.isClosed.inter P.isOpen.isClosed_compl)).fintype
    have hl (j : J) : j.val < Y := by
      have hk : (j.val : Set A.X) ⊆ C := j.property.1
      refine lt_of_le_of_ne (hk.trans inter_subset_left) (fun he => ?_)
      obtain ⟨x, hx, hy⟩ := P.nonempty
      rw [he] at hk
      exact (hk hy).2 hx
    choose G hG using fun j : J => ih j.val (hl j)
    refine ⟨S ∪ T ∪ Finset.univ.biUnion G, fun Z hz hZ => ?_⟩
    by_cases hx : ∃ x : P.B.X, P.val x ∈ (Z : Set A.X)
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨W, hW, rfl⟩ := special_lift P hZ hz hx
      exact (hT S W (hS W hW)).mono Finset.subset_union_left
    have hC : Z ∈ inside C := by
      refine fun z hw => ⟨hz hw, fun hU => ?_⟩
      obtain ⟨x, rfl⟩ := P.range_val.ge ⟨hU, hz hw⟩
      exact hx ⟨x, hw⟩
    have inc := sdim_strictMono A.smooth.1
    obtain ⟨W, hW, he⟩ := exists_maximal_above sdim (inside C) (sdim (whole A.X))
      (fun _ _ => inc.monotone (le_whole _)) (fun _ _ _ _ e => inc e) hC
    let j : J := ⟨W, hW⟩
    exact (hG j Z he hZ).mono fun a ha => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩)

end SpinProduct.HasTernaryIdeals
end
end ZilberPink.Coordinates

/-!
## Isolated exceptional points algebraic over finitely generated fields
-/

namespace ZilberPink.Coordinates.Variation
open Set RationalAdvance OrbitLoss
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r}

/-- One parameter set, independent of the isolated point. -/
theorem CommonField.isolated_parameters (h : V.CommonField (A := A)) (Y : Subvariety A.X) :
    ∃ S : Finset ℂ, ∀ x ∈ V.maximalDropsIn Y, ∀ i,
      IsAlgebraic (IntermediateField.adjoin ℚ (S : Set ℂ)) (A.M.normalizedCoords x i) := by
  obtain ⟨S, hS⟩ := h.optima
  obtain ⟨T, hT⟩ := hS (Y : Set A.X) Y.isClosed
  refine ⟨S ∪ T, fun x hx i => ?_⟩
  have he : A.CountableConjugates (S ∪ T) {x} := hT (point x) (.inl (V.maximalDropsIn_optimal hx))
  exact he.point _ (fun _ ha => IntermediateField.subset_adjoin ℚ _ ha) i

/-- For each input and field a separate bound is allowed. -/
def IsolatedFieldBound (V : Variation A.M r) : Prop :=
  ∀ Y : Subvariety A.X, 0 < sdim Y → V.data.p Y = sdim Y → ∀ S : Finset ℂ,
    ∃ N : ℕ, ∀ x ∈ V.maximalDropsIn Y,
      (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (S : Set ℂ)) (A.M.normalizedCoords x i)) →
        lieDenominator V (point x) ≤ N

theorem CommonField.criterion (h : V.CommonField (A := A)) :
    V.FiniteOptima ↔ V.IsolatedFieldBound (A := A) := by
  constructor
  · intro ho Y _ _ _
    obtain ⟨N, hN⟩ := (finite_isolated_iff_denominator V Y Subset.rfl).mp (V.finite_maximalDropsIn ho Y)
    exact ⟨N, fun x hx _ => hN x hx⟩
  intro he
  letI := A.M.noetherian
  apply (nonDenseDrops_iff_finite_optima V.data.e A.smooth.1).mp
  intro Y
  apply boundsDrops_of_isolated
  intro Z _ _
  apply V.not_dense_of_finite_maximalDropsIn
  rcases (V.maximalDropsIn Z).eq_empty_or_nonempty with hn | ⟨x, hx⟩
  · rw [hn]
    exact finite_empty
  obtain ⟨hd, hp⟩ := isolated_full_period hx
  obtain ⟨S, hS⟩ := h.isolated_parameters Z
  obtain ⟨N, hN⟩ := he Z hd hp S
  exact (finite_isolated_iff_denominator V Z Subset.rfl).mpr ⟨N, fun y hy => hN y hy (hS y hy)⟩

end
end ZilberPink.Coordinates.Variation
