import ZilberPink.AAWFamily

/-!
# Spreading finitely many algebraic subsets simultaneously

The sets may live in different projective spaces. A single
marked parameter encodes their coefficients. The parameter
space and incidence sets are invariant under automorphisms
fixing the algebraic numbers.
-/

namespace ZilberPink.Coordinates.Spread

open Set ProjectiveModel

structure Parameter where
  D : ModelObj
  stable : D.M.StableOverAlgebraics
  compact : D.M.ClassicallyCompact
  b : D.X

structure Condition where
  B : ModelObj
  stable : B.M.StableOverAlgebraics
  A : Set B.X
  closed : IsClosed A

def Parameter.Codes (P : Parameter) (S : Condition) : Prop :=
  ∃ R : Set (P.D.M.Product S.B.M), IsClosed R ∧
    (∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre S.B.M P.stable S.stable).act σ) R R) ∧
    ∀ x, Product.mk P.b x ∈ R ↔ x ∈ S.A

theorem Condition.exists_parameter (S : Condition) : ∃ P : Parameter, P.Codes S := by
  obtain ⟨D,R,x,hx,hc,he⟩ := S.B.exists_projective_coefficient_family S.stable S.closed
  let P : Parameter := ⟨D.ambient,D.ambient_stable,D.ambient_projective.classicallyCompact,x⟩
  let h := D.ambient.M.stableOverAlgebraics_segre S.B.M D.ambient_stable S.stable
  exact ⟨P,_,hc,fun σ => mapsTo_iff_image_subset.mpr (h.image_eq_of_definedOverAlgebraics he σ).subset,
    fun y => Set.ext_iff.mp hx y⟩

namespace Parameter

variable (P Q : Parameter)

noncomputable def product : Parameter where
  D := P.D.product Q.D
  stable := P.D.M.stableOverAlgebraics_segre Q.D.M P.stable Q.stable
  compact := P.D.M.classicallyCompact_segre Q.D.M P.compact Q.compact
  b := ⟨P.b,Q.b⟩

theorem codes_of_map {S : Condition} {f : P.D.X → Q.D.X}
    (hf : P.D.M.RegularInCharts Q.D.M f) (he : ∀ σ x, f (P.stable.act σ x) = Q.stable.act σ (f x))
    (hb : f P.b = Q.b) (hQ : Q.Codes S) : P.Codes S := by
  obtain ⟨R,hc,hr,hb'⟩ := hQ
  let F : P.D.M.Product S.B.M → Q.D.M.Product S.B.M := fun u => ⟨f u.fst,u.snd⟩
  have hF : Continuous F :=
    ((hf.comp (P.D.M.regular_fst S.B.M)).segreMk (P.D.M.regular_snd S.B.M)).continuous
  refine ⟨F ⁻¹' R,hc.preimage hF,fun σ x hx => ?_,fun y => ?_⟩
  · have h := hr σ (show F x ∈ R from hx)
    rw [Q.D.M.act_segre S.B.M Q.stable S.stable] at h
    rw [P.D.M.act_segre S.B.M P.stable S.stable]
    simpa only [mem_preimage,F,he] using h
  change Product.mk (f P.b) y ∈ R ↔ _
  rw [hb,hb']

theorem product_codes_left {S : Condition} (h : P.Codes S) : (P.product Q).Codes S := by
  refine (P.product Q).codes_of_map P (P.D.M.regular_fst Q.D.M) ?_ rfl h
  exact fun σ x => congrArg Product.fst (P.D.M.act_segre Q.D.M P.stable Q.stable σ x)

theorem product_codes_right {S : Condition} (h : Q.Codes S) : (P.product Q).Codes S := by
  refine (P.product Q).codes_of_map Q (P.D.M.regular_snd Q.D.M) ?_ rfl h
  exact fun σ x => congrArg Product.snd (P.D.M.act_segre Q.D.M P.stable Q.stable σ x)

end Parameter

theorem exists_parameter {S : Set Condition} (h : S.Finite) :
    ∃ P : Parameter, ∀ s ∈ S, P.Codes s := by
  induction S,h using Set.Finite.induction_on with
  | empty =>
    let D := Ambient.obj 1 one_pos
    exact ⟨⟨D.ambient,D.ambient_stable,D.ambient_projective.classicallyCompact,Classical.arbitrary _⟩,
      fun _ h => h.elim⟩
  | @insert s S _ _ ih =>
    obtain ⟨P,hP⟩ := s.exists_parameter
    obtain ⟨Q,hQ⟩ := ih
    refine ⟨P.product Q,?_⟩
    rintro _ (rfl|hm)
    · exact P.product_codes_left Q hP
    exact P.product_codes_right Q (hQ _ hm)

end ZilberPink.Coordinates.Spread
