import ZilberPink.HeckeRatio.Locus
import ZilberPink.HeckeRatio.Curves

/-!
# Ordinary Hecke matches on a plane equation

The two pure terms of top degree ensure comparability at
infinity. The diagonal contributes only finitely many values.
No smoothness or irreducibility of the equation is required.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Set Coordinates TriangleCusp Pole
noncomputable section

theorem plane_archimedean (F : MvPolynomial (Fin 2) Coeff) {d : ℕ} (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (hx : F.coeff (Finsupp.single 0 d) ≠ 0) (hy : F.coeff (Finsupp.single 1 d) ≠ 0)
    (hn : ∃ v : ℂ, aeval ![v,v] F ≠ 0) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → aeval ![(x:ℂ),(y:ℂ)] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
      (x:ℂ)+768 ∉ Andre.singular →
      Real.log (max ‖(x:ℂ)‖ 1) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e := by
  obtain ⟨B,M,hB,_,hM⟩ := plane_multiplier_bounds F hd ht hx
  obtain ⟨L,hL⟩ := extreme_bound F 0 1 (by decide) hd ht hx
  obtain ⟨D,hD⟩ := extreme_bound F 1 0 (by decide) hd ht hy
  obtain ⟨S,hS,h⟩ := plane_curves F hn
  choose k hk using fun Z : ↥S => comparable_archimedean (hS _ Z.property) hB M L D
  obtain ⟨i,hi⟩ := Finite.exists_le k
  obtain ⟨T,hT⟩ := ((diagonal_finite F hn).image norm).bddAbove
  obtain ⟨j,hj⟩ := estimate_bounded (B:=B) (M:=M) T
  have hb (x y : ℂ) (he : aeval ![x,y] F = 0) : Estimate B M (max i j) x y := by
    by_cases hn : x = y
    · subst y
      exact (hj x x (hT ⟨x,he,rfl⟩)).mono (le_max_right ..)
    obtain ⟨Z,hZ,hc⟩ := h x y he
    exact (hk ⟨Z,hZ⟩ x y hc hn (hL _ he) (hD _ he)).mono ((hi _).trans (le_max_left ..))
  let e := max i j + 1
  refine ⟨e,e,Nat.one_le_cast.mpr (by unfold e;omega),fun K _ x y {N} hN he hc ho => ?_⟩
  have hg (w : K) : IsAlgebraic ℚ (w:ℂ) := ((IsIntegral.of_finite ℚ w).map K.val).isAlgebraic
  refine (hb _ _ he).mono (show max i j ≤ e by unfold e;omega) N hN hc ho K x.property y.property ?_
  intro A z hA hz hu hv
  rw [hu,hv] at he
  exact hM hN hA hz (hu ▸ hg x) (hv ▸ hg y) he

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# The archimedean orbit on a plane curve

Conjugate the equation and both modular invariants together.
A field automorphism preserves the field degree, the Hecke
correspondence and the ordinary condition. Only finitely many
conjugate equations arise.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open Set MvPolynomial
noncomputable section

def restrictAut (σ : ℂ ≃+* ℂ) : Coeff →+* Coeff where
  toFun x := ⟨σ (x:ℂ),mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom σ.toRingHom.toRatAlgHom (mem_algebraicClosure_iff.mp x.property))⟩
  map_mul' _ _ := Subtype.ext (map_mul σ _ _)
  map_one' := Subtype.ext (map_one σ)
  map_add' _ _ := Subtype.ext (map_add σ _ _)
  map_zero' := Subtype.ext (map_zero σ)

theorem ordinary_conjugate {x : ℂ} (h : x ∉ Andre.singular) (σ : ℂ ≃+* ℂ) :
    σ x ∉ Andre.singular := by
  rw [Andre.singular_eq] at h ⊢
  rintro ⟨y,hy,he⟩
  exact h ⟨σ.symm y,exceptional_stable hy σ.symm,
    (map_jInvariant σ.symm y).symm.trans (σ.symm_apply_eq.mpr he)⟩

private theorem map_plane (σ : ℂ ≃+* ℂ) (x y : ℂ) (F : MvPolynomial (Fin 2) Coeff) :
    aeval ![σ x,σ y] (map (restrictAut σ) F) = σ (aeval ![x,y] F) := by
  have he : ![σ x,σ y] = fun i => σ (![x,y] i) := by ext i;fin_cases i <;>rfl
  rw [he]
  change eval₂Hom _ _ _ = σ.toRingHom _
  rw [eval₂Hom_map_hom,map_aeval]
  rfl

private theorem finite_equations (F : MvPolynomial (Fin 2) Coeff) :
    (range fun σ : ℂ ≃+* ℂ => map (restrictAut σ) F).Finite := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    apply ((hp.prod hq).image (fun x => x.1+x.2)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨(_, _),⟨mem_range_self σ,mem_range_self σ⟩,(map_add ..).symm⟩
  | monomial n x =>
    have hx : IsAlgebraic ℚ (x:ℂ) := mem_algebraicClosure_iff.mp x.property
    have h := (finite_conjugates hx).preimage (f:=fun y : Coeff => (y:ℂ)) Subtype.val_injective.injOn
    apply (h.image (fun y => monomial n y)).subset
    rintro _ ⟨σ,rfl⟩
    exact ⟨restrictAut σ x,mem_range_self σ,(map_monomial ..).symm⟩

/-- A plane equation with both pure terms of highest degree and
no diagonal component. -/
structure TwoExtremes (F : MvPolynomial (Fin 2) Coeff) (d : ℕ) : Prop where
  positive : 0 < d
  degree_le : F.totalDegree ≤ d
  first : F.coeff (Finsupp.single 0 d) ≠ 0
  second : F.coeff (Finsupp.single 1 d) ≠ 0
  diagonal : ∃ z : ℂ, aeval ![z,z] F ≠ 0

private theorem TwoExtremes.map {F : MvPolynomial (Fin 2) Coeff} {d : ℕ}
    (h : TwoExtremes F d) (σ : ℂ ≃+* ℂ) : TwoExtremes (map (restrictAut σ) F) d := by
  obtain ⟨z,hz⟩ := h.diagonal
  have he := support_map_of_injective F (restrictAut σ).injective
  refine ⟨h.positive,(totalDegree_le_of_support_subset he.subset).trans h.degree_le,
    ?_,?_,σ z,?_⟩
  · rw [←mem_support_iff,he,mem_support_iff];exact h.first
  · rw [←mem_support_iff,he,mem_support_iff];exact h.second
  rwa [map_plane,_root_.map_ne_zero]

private def ArchBound (F : MvPolynomial (Fin 2) Coeff) (C : ℝ) (e : ℕ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
    0 < N → aeval ![(x:ℂ),(y:ℂ)] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
    (x:ℂ)+768 ∉ Andre.singular →
    Real.log (max ‖(x:ℂ)‖ 1) ≤ C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e

theorem plane_orbit (F : MvPolynomial (Fin 2) Coeff) (d : ℕ) (h : TwoExtremes F d) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → aeval ![(x:ℂ),(y:ℂ)] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
      (x:ℂ)+768 ∉ Andre.singular → ∀ σ : ℂ ≃+* ℂ,
        ‖σ (x:ℂ)‖ ≤ Real.exp (C*((Module.finrank ℚ K:ℝ)*(1+Real.log N))^e) := by
  let f := fun σ : ℂ ≃+* ℂ => map (restrictAut σ) F
  letI : Finite (range f) := (finite_equations F).to_subtype
  have hg (G : range f) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ArchBound G.val C e := by
    obtain ⟨σ,hσ⟩ := G.property
    rw [←hσ]
    have hh := h.map σ
    exact plane_archimedean _ hh.positive hh.degree_le hh.first hh.second hh.diagonal
  choose a b ha hb using hg
  obtain ⟨C,hC⟩ := Finite.exists_le a
  obtain ⟨e,he⟩ := Finite.exists_le b
  have hC' : 1 ≤ C := (ha ⟨f (RingEquiv.refl ℂ),mem_range_self _⟩).trans (hC _)
  refine ⟨C,e,hC',fun K _ x y {N} hN hh hr ho σ => ?_⟩
  let G : range f := ⟨f σ,mem_range_self σ⟩
  let φ := σ.toRingHom.toRatAlgHom
  let L := K.map φ
  let g := K.equivMap φ
  have : FiniteDimensional ℚ L := g.toLinearEquiv.finiteDimensional
  have : NumberField L := NumberField.of_module_finite ℚ L
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ L := g.toLinearEquiv.finrank_eq
  have hs (u : K) : (g u:ℂ)+768 = σ ((u:ℂ)+768) := by rw [map_add,map_ofNat];rfl
  have hv := hb G L (g x) (g y) hN
    (by change aeval ![σ (x:ℂ),σ (y:ℂ)] (map (restrictAut σ) F) = 0
        rw [map_plane,hh,map_zero])
    (by rw [hs,hs];exact hr.map hN σ) (by rw [hs];exact ordinary_conjugate ho σ)
  rw [←hdeg] at hv
  change Real.log (max ‖σ (x:ℂ)‖ 1) ≤ _ at hv
  have h₃ : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have h₄ := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have h₅ : 1 ≤ (Module.finrank ℚ K:ℝ)*(1+Real.log N) :=
    one_le_mul_of_one_le_of_one_le h₃ (le_add_of_nonneg_right h₄)
  refine (le_max_left _ 1).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp ?_)
  exact hv.trans (mul_le_mul (hC G) (pow_le_pow_right₀ h₅ (he G)) (by positivity) (by positivity))

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
