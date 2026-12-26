import ZilberPink.TraceCorrespondence.Coefficients
import ZilberPink.RiemannArithmeticProfinite
import ZilberPink.ZTPunctured
import ZilberPink.ArithmeticLineAction
import ZilberPink.AOStabilizer

/-!
# Finite quotients at a complex mark

The equations of a connected cover and the coordinates above the mark
involve only finitely many complex numbers. Fixing these parameters
fixes the turn at every completed loop. Finite generation lets us do
this simultaneously for all continuous homomorphisms to a given finite
group, whose substitution kernel is normal and of finite index.
-/

namespace ZilberPink.RiemannCover

open PathCover Trace Set Function Filter
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {n : ℕ}

theorem Model.turn_parameters (M : Model P n) [ConnectedSpace M.Ω] (x : punctured P) :
    ∃ D : Finset ℂ, ∀ σ : baseAut x, (∀ c ∈ D, σ.val c = c) →
      ∀ a, M.turn x (profiniteAction x σ a) = M.turn x a := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian M.F.ideal
  have he v : v ∈ range M.F.pos ↔ v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0 := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(M.π u).property, fun p hp => (M.F.in_ideal p).mp (hF ▸ Submodule.subset_span hp) u⟩
    rintro ⟨hv, hz⟩
    have hh : M.F.ideal ≤ RingHom.ker (MvPolynomial.eval v) := by
      rw [← hF, Submodule.span_le]
      exact hz
    exact M.F.realized ⟨v, fun _ hp => hh hp, (Energy.Characters.Equation.System.cut_ne_zero v).mpr hv⟩
  let E := F.biUnion fun p => p.coeffs
  have hB := finite_range (fun u : M.layer x × Fin (n+1) => M.F.pos u.1.val u.2)
  refine ⟨E ∪ hB.toFinset, fun σ hs a => ?_⟩
  have hp (p : PrimeChart.Pol (n+1)) (h : p ∈ F) : p.map σ.val.toRingHom = p := by
    ext i
    rw [MvPolynomial.coeff_map]
    by_cases hi : p.coeff i = 0
    · rw [hi, map_zero]
    exact hs _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, h, MvPolynomial.coeff_mem_coeffs i hi⟩))
  have hi v : σ.val ∘ v ∈ range M.F.pos ↔ v ∈ range M.F.pos := by
    rw [he, he]
    refine and_congr (σ.property.2 _).not.symm (forall₂_congr fun p hf => ?_)
    have hh := MvPolynomial.map_eval σ.val.toRingHom v p
    rw [hp p hf] at hh
    change MvPolynomial.eval (σ.val.toRingHom ∘ v) p = 0 ↔ _
    rw [← hh, map_eq_zero]
  have e : M.Conjugate σ.val M := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact (hi v).mpr hv
    intro v hv
    have h : σ.val ∘ (σ.val.symm ∘ v) = v := funext fun _ => σ.val.apply_symm_apply _
    exact ⟨_, (hi _).mp (h.symm ▸ hv), h⟩
  have ht (t : M.layer x) : e.lift σ.property.1 t = t := by
    apply Subtype.ext
    apply M.F.pos_inj
    change M.F.pos (e.map t.val) = _
    rw [e.pos]
    exact funext fun i => hs _ (Finset.mem_union_right _ (hB.mem_toFinset.mpr ⟨(t,i),rfl⟩))
  exact Equiv.ext fun t => by simpa only [ht] using (matches_profiniteAction x σ a n M M e t).symm

variable {H : Type} [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]

theorem probe_parameters (ρ : Completed x →* H) (hc : Continuous ρ) :
    ∃ D : Finset ℂ, ∀ σ : baseAut x, (∀ c ∈ D, σ.val c = c) → ∀ a, ρ (profiniteAction x σ a) = ρ a := by
  let f := ρ.comp (eta _)
  haveI := Subgroup.finiteIndex_ker f
  obtain ⟨n, M, t, _, hm, he⟩ := Presentations.realize (enough P) x (FiniteIndexNormalSubgroup.ofSubgroup f.ker)
  letI := hm
  have ht (a : Completed x) : ∃ g, M.permutes x g t = M.turn x a t ∧ f g = ρ a := by
    have hu := (M.continuous_turn x t).continuousAt.eventually ((isOpen_discrete {M.turn x a t}).eventually_mem rfl)
    have hv := hc.continuousAt.eventually ((isOpen_discrete {ρ a}).eventually_mem rfl)
    obtain ⟨_, ⟨hu, hv⟩, ⟨g, rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta (Loops x) a) _ (hu.and hv)
    change M.turn x (eta _ g) t = M.turn x a t at hu
    exact ⟨g, by rwa [M.turn_eta] at hu, hv⟩
  obtain ⟨D, hD⟩ := M.turn_parameters x
  refine ⟨D, fun σ hs a => ?_⟩
  obtain ⟨g, hg, hg'⟩ := ht (profiniteAction x σ a)
  obtain ⟨w, hw, hw'⟩ := ht a
  rw [hD σ hs a] at hg
  have h := (he g w).mp (hg.trans hw.symm)
  change (g : Loops x ⧸ f.ker) = w at h
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hg', hw'] at h
  exact h

variable {B : Type} [Group B] (G : B →* baseAut x)

theorem finite_probe_kernel (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H] :
    ∃ N : Subgroup B, N.Normal ∧ N.FiniteIndex ∧
      (∃ D : Finset ℂ, ∀ b, (∀ c ∈ D, (G b).val c = c) → b ∈ N) ∧
      ∀ b, b ∈ N ↔ ∀ (ρ : Completed x →* H), Continuous ρ → ∀ a, ρ (profiniteAction x (G b) a) = ρ a := by
  classical
  obtain ⟨S, hs, hg⟩ := Coordinates.AffineLine.finite_alphabet P x
  haveI := hs.to_subtype
  have hsg : Subgroup.closure (range (Subtype.val : S → Loops x)) = ⊤ := by
    rw [Subtype.range_coe]
    apply top_unique
    intro g _
    have h : Submonoid.closure S ≤ (Subgroup.closure S).toSubmonoid :=
      Submonoid.closure_le.mpr Subgroup.subset_closure
    exact h (show g ∈ Submonoid.closure S by rw [hg]; trivial)
  let α := (profiniteAction x).comp G
  have ha b : Continuous (α b) := continuous_profiniteAction x (G b)
  let N := substitutionKernel α ha H
  haveI := finite_continuousReps (M := H) (eta _) (dense_eta _) _ hsg
  have he b : b ∈ N ↔ ∀ (ρ : Completed x →* H), Continuous ρ → ∀ a, ρ (profiniteAction x (G b) a) = ρ a := by
    rw [← N.inv_mem_iff]
    change substitutions α ha b⁻¹ = 1 ↔ _
    constructor
    · intro hb ρ hc a
      have h := congrArg (fun e : Equiv.Perm (ContinuousReps (Completed x) H) => (e ⟨ρ,hc⟩).val a) hb
      change ρ (α b⁻¹⁻¹ a) = _ at h
      rwa [inv_inv] at h
    intro hb
    apply Equiv.ext
    intro ρ
    apply Subtype.ext
    apply MonoidHom.ext
    intro a
    change ρ.val (α b⁻¹⁻¹ a) = ρ.val a
    rw [inv_inv]
    exact hb ρ.val ρ.property a
  refine ⟨N, inferInstanceAs (substitutions (M := H) α ha).ker.Normal, Subgroup.finiteIndex_ker _, ?_, he⟩
  letI := Fintype.ofFinite (ContinuousReps (Completed x) H)
  choose D hD using fun ρ : ContinuousReps (Completed x) H => probe_parameters ρ.val ρ.property
  refine ⟨Finset.univ.biUnion D, fun b hb => (he b).mpr fun ρ hc => ?_⟩
  exact hD ⟨ρ, hc⟩ (G b) (fun c h => hb c (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩))

theorem action_eq_one_of_probes
    (h : ∀ N : Subgroup B, N.Normal → N.FiniteIndex →
      (∃ D : Finset ℂ, ∀ b, (∀ c ∈ D, (G b).val c = c) → b ∈ N) → N = ⊤) (b : B) :
    profiniteAction x (G b) = 1 := by
  apply MulEquiv.ext
  intro a
  apply Subtype.ext
  funext U
  let d := ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of (Loops x))
  let π := (ProfiniteGrp.limitCone d).π.app U
  haveI : Finite (d.obj U) := inferInstanceAs (Finite (Loops x ⧸ U.toSubgroup))
  obtain ⟨N, hn, hf, hc, he⟩ := finite_probe_kernel G (d.obj U)
  exact (he b).mp (by rw [h N hn hf hc]; trivial) π.hom.toMonoidHom π.hom.continuous_toFun a

abbrev markField (x : punctured P) := IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))

theorem baseAut_of_fixing {σ : ℂ ≃+* ℂ} (h : ∀ t ∈ insert x.val P, σ t = t) : σ ∈ baseAut x := by
  have hp t (ht : t ∈ P) := h t (Finset.mem_insert_of_mem ht)
  refine ⟨h _ (Finset.mem_insert_self ..),fun t => ⟨fun ht => (hp _ ht).symm ▸ ht,fun ht => ?_⟩⟩
  exact σ.injective (hp _ ht) ▸ ht

open Cardinal in
theorem countable_markField (x : punctured P) :
    Countable (IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))) := by
  let D := insert x.val (P : Set ℂ)
  haveI : Countable D := (P.finite_toSet.insert _).countable.to_subtype
  exact mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ D).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))

open Cardinal in
theorem countable_markClosure (x : punctured P) :
    Countable (algebraicClosure (IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))) ℂ) := by
  let K := IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))
  haveI : Countable K := countable_markField x
  haveI : IsAlgClosure K (algebraicClosure K ℂ) := algebraicClosure.isAlgClosure K ℂ
  exact mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans
    (max_le mk_le_aleph0 le_rfl))

/-- Dependence only on the relative algebraic closure of the
field of the punctures and the base point. -/
theorem action_one_of_fixing
    (σ : baseAut x)
    (hf : ∀ c : algebraicClosure (IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))) ℂ,
      σ.val c.val = c.val) :
    profiniteAction x σ = 1 := by
  let K := IntermediateField.adjoin ℚ (insert x.val (P : Set ℂ))
  let L := algebraicClosure K ℂ
  haveI : Countable L := countable_markClosure x
  haveI : IsAlgClosure K L := algebraicClosure.isAlgClosure K ℂ
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have hB (u : ℂ ≃ₐ[L] ℂ) : u.toRingEquiv ∈ baseAut x := by
    have hv (v : ℂ) (h : v ∈ insert x.val (P : Set ℂ)) : u v = v :=
      u.commutes (algebraMap K L ⟨v, IntermediateField.subset_adjoin ℚ _ h⟩)
    refine ⟨hv _ (mem_insert _ _), fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · change u v ∈ P
      rwa [hv v (mem_insert_of_mem _ h)]
    change u v ∈ P at h
    exact u.injective (hv (u v) (mem_insert_of_mem _ h)) ▸ h
  let G : (ℂ ≃ₐ[L] ℂ) →* baseAut x :=
    { toFun := fun u => ⟨u.toRingEquiv, hB u⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let u : ℂ ≃ₐ[L] ℂ := AlgEquiv.ofRingEquiv (f := σ.val) hf
  change profiniteAction x (G u) = 1
  apply action_eq_one_of_probes G _ u
  rintro N hn _ ⟨D, hD⟩
  letI := hn
  exact normal_eq_top_of_fixing L N D hD

end
end ZilberPink.RiemannCover

/-!
## The marked action for arbitrary complex punctures

Work with all automorphisms of the complex field preserving
the set of punctures and fixing the marked point.
-/

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover Arithmetic
noncomputable section
variable {P : Finset ℂ} (x : Space P)

def complexAction : baseAut (planePoint x) →* MulAut ((model P).LoopCompletion x) :=
  (MulAut.congr (planeEquiv x).symm).toMonoidHom.comp (profiniteAction _)

theorem continuous_complexAction (σ : baseAut (planePoint x)) : Continuous (complexAction x σ) :=
  (planeEquiv_symm_continuous x).comp ((continuous_profiniteAction _ σ).comp (planeEquiv_continuous x))

theorem finite_of_complex {K : Type} (χ : (model P).LoopCompletion x → K)
    (h : (traceOrbit (complexAction x) χ).Finite)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val) :
    (traceOrbit (galoisAction hp hx) χ).Finite := by
  refine h.subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨extension g,rfl⟩

end
end ZilberPink.Coordinates.AffineLine
