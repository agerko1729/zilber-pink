import ZilberPink.SpinGraphConstruct
import ZilberPink.SpinConjugatePair
import ZilberPink.SpinGraphBranch
import ZilberPink.LegendreRecenter
import ZilberPink.LegendreGraphConjugacy
import ZilberPink.SpinLoopSpectrum
import ZilberPink.SpinLiftCriterion
import ZilberPink.ScottMeridian

/-!
# Infinite order at one puncture suffices in rank three
-/

/-! Choosing a simple branch point while keeping the correspondence moving. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open MvPolynomial
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.exists_simple (J : Branch P Q A B) :
    ∃ K : Branch P Q A B, eval ![K.x,K.f 0] (pderiv 1 K.p) ≠ 0 := by
  obtain ⟨q,hq,hf⟩ := Legendre.PlaneGraph.frequently_simple J.hp J.eqn
  let G := fun t => J.G (J.x+t)
  let H := J.H ∘ J.f
  let u := fun t => tau (H t)
  have hc : Continuous (fun t : ℂ => J.x+t) := continuous_const.add continuous_id
  have hx : Tendsto (fun t : ℂ => J.x+t) (𝓝 0) (𝓝 J.x) := by simpa using hc.tendsto 0
  have hG : AnalyticAt ℂ G 0 := (analytic_of_linear J.linearG).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero J.x)
  have hH : AnalyticAt ℂ H 0 := (analytic_of_linear J.linearH).comp J.hf
  have hT := LogDegree.analytic_entry (LogDegree.analytic_inverse hH J.detH)
  have ht : AnalyticAt ℂ u 0 := (hT 0 0).div (hT 1 0) J.denom
  have hp : ∀ᶠ t in 𝓝 (0:ℂ), (G t).det ≠ 0 ∧ (H t).det ≠ 0 ∧ ((H t)⁻¹) 1 0 ≠ 0 ∧ Related J.j (G t) (H t) := by
    have hg : ContinuousAt (fun t => (G t).det) 0 := continuous_id.matrix_det.continuousAt.comp hG.continuousAt
    have hh : ContinuousAt (fun t => (H t).det) 0 := continuous_id.matrix_det.continuousAt.comp hH.continuousAt
    exact (hg.eventually_ne (by simpa [G] using J.detG)).and ((hh.eventually_ne J.detH).and
      (((hT 1 0).continuousAt.eventually_ne J.denom).and J.relation))

  have hh := (hx.eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds J.hx)).and
    (J.hf.continuousAt.eventually (Q.finite_toSet.isClosed.isOpen_compl.mem_nhds J.hy))
  have hl := (hx.eventually J.linearG.eventually_nhds).and (J.hf.continuousAt.eventually J.linearH.eventually_nhds)
  have hr := (J.hf.eventually_analyticAt.and ht.eventually_analyticAt).and (ht.deriv.continuousAt.eventually_ne J.moving)
  obtain ⟨s,hd,⟨hx,hy⟩,⟨hg,hh⟩,⟨⟨ha,hu⟩,hm⟩,he,hp⟩ :=
    (hf.and_eventually (hh.and (hl.and (hr.and (hq.eventually_nhds.and hp.eventually_nhds))))).exists
  have hn : q ≠ 0 := by intro h; simp [h] at hd
  have htrans : Tendsto (fun t : ℂ => s+t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun t : ℂ => s+t)).tendsto 0
  have he' : ∀ᶠ t in 𝓝 0, eval ![J.x+s+t,J.f (s+t)] q = 0 := by
    simpa only [add_assoc] using htrans.eventually he
  have hr' : ∀ᶠ t in 𝓝 0, Related J.j (J.G (J.x+s+t)) (J.H (J.f (s+t))) := by
    filter_upwards [htrans.eventually hp] with t ht
    simpa only [G,H,Function.comp_apply,add_assoc] using ht.2.2.2
  have hm' : deriv (fun t => u (s+t)) 0 ≠ 0 := by
    have hu' : HasDerivAt u (deriv u s) (s+0) := by simpa using hu.differentiableAt.hasDerivAt
    have h := (hu'.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add s)).deriv
    rw [show deriv (fun t => u (s+t)) 0 = deriv u s from h.trans (mul_one _)]
    exact hm
  let K : Branch P Q A B :=
    ⟨J.x+s,J.j,J.G,J.H,fun t => J.f (s+t),q,hx,by simpa using hy,
      ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero s),hn,he',hg,by simpa using hh,
      hp.self_of_nhds.1,by simpa [H] using hp.self_of_nhds.2.1,hr',by simpa [H] using hp.self_of_nhds.2.2.1,hm'⟩
  exact ⟨K,by simpa only [K,add_zero] using hd⟩

end
end ZilberPink.Fuchsian.SpinSquare

/-! Algebraic plane branches of the moving projective correspondence persist under arithmetic conjugation. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open OrbitDescent.Jet ConjugateReturn
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.conjugate (h : Branch P Q A B) (σ : ArithmeticAut) (hA : Regular P A) (hB : Regular Q B) :
    Nonempty (Branch (P.image σ) (Q.image σ) (conjugate σ A) (conjugate σ B)) := by
  obtain ⟨J,hd⟩ := h.exists_simple
  obtain ⟨f,hf,h₀,hC⟩ := Legendre.PlaneGraph.exists_conjugate σ J.hf J.eqn hd
  have hD : RationalPair σ.toRingEquiv (Legendre.PlaneGraph.point J.x J.f)
      (Legendre.PlaneGraph.point (σ J.x) f) J.f f := RationalPair.coord 1
  obtain ⟨G,hG,hg,hg'⟩ := EllipticMotion.exists_conjugate hA J.hx J.linearG J.detG σ
  obtain ⟨H,hH,hh,hh'⟩ := EllipticMotion.exists_conjugate hB J.hy J.linearH J.detH σ
  have he (i j : Fin 2) : GermPair σ (fun t => J.H (J.f t) i j) (fun t => H (f t) i j) := by
    have hv := (hD.germPair hC).sub (GermPair.const σ (J.f 0))
    have hw := (hh' i j).compose hv (sub_self _) (by rw [h₀,sub_self])
    simpa only [comp_def,add_sub_cancel] using hw
  obtain ⟨hden,hr,hm⟩ := paired_conic (G:=fun t => J.G (J.x+t)) (G':=fun t => G (σ J.x+t))
    (H:=fun t => J.H (J.f t)) (H':=fun t => H (f t)) hg' he J.detH J.denom J.relation J.moving
  let p := J.p.map σ.toRingHom
  have hp : p ≠ 0 := fun hu => J.hp (MvPolynomial.map_injective _ σ.injective (hu.trans (map_zero _).symm))
  have hq : ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![σ J.x+t,f t] p = 0 :=
    ((RationalPair.polynomial σ.toRingEquiv _ _ J.p).germPair hC).zero_iff.mp J.eqn
  have hx : σ J.x ∉ P.image σ := by simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using J.hx
  have hy : f 0 ∉ Q.image σ := by simpa only [h₀,Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using J.hy
  exact ⟨⟨σ J.x,J.j,G,H,f,p,hx,hy,hf,hp,hq,hG,h₀.symm ▸ hH,hg,h₀.symm ▸ hh,hr,hden,hm⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare

/-! Integral ordinary conjugate spectra from a single projective correspondence. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion AffineLine Infinitesimal.Equations.Filtered
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}
    {V : Variation (model P) 3} {W : Variation (model Q) 2}
    (h : Branch P Q A B) (R : Realization V A) (hA : LogarithmicEnds P A)
    (S : Realization W B) (hB : LogarithmicEnds Q B)
include h R hA S hB

theorem Branch.omitsDisks (y : punctured P) : OmitsDisks V y := by
  have hc : {z : ℂ | IsAlgebraic ℚ z}.Countable := by
    refine (countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono fun z hz => ?_
    exact mem_iUnion.mpr ((HeightBox.exists_scalars_iff _).mpr hz)
  refine EllipticMotion.omits_of_countable R hA hc ?_ y
  intro σ z
  obtain ⟨J⟩ := h.conjugate σ (R.regular_of_logarithmicEnds hA) (S.regular_of_logarithmicEnds hB)
  exact J.algebraic_spectrum R hA S hB z

theorem Branch.integral_spectra : IntegralSpectra P A :=
  (omitsDisks_iff_spectra R hA (EllipticMotion.analytic_conjugates (R.regular_of_logarithmicEnds hA))).mp
    (h.omitsDisks R hA S hB (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Ordinary conjugate spectra in rank three with a rational isotropic ray

A rational change of marking suffices. The comparison uses a local
algebraic correspondence with the Legendre line and need not lift the
monodromy integrally through the symmetric square.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

open PathCover ScottMotion Infinitesimal.Equations.Filtered
variable {i : Space P}

theorem omits_of_isotropic (hq : Isotropic (V.Q i)) (w : punctured P) : OmitsDisks V w := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact EllipticMotion.of_period_zero h
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨n,hw,hs⟩ := exists_shift hn
  let W := V.tateShift n
  have hb := V.polarized i i (V.covers i)
  obtain ⟨e,he⟩ := hq.coordinates hb.symmetric_three hb.nondegenerate
  obtain ⟨A,C,_,ha,hC⟩ := W.exists_regular_realization
  obtain ⟨B,S,_,hb',hS⟩ := Legendre.usual.variation.exists_regular_realization
  obtain ⟨H⟩ := exists_branch (C:=C) (S:=S) hC hS hw hs (hn.trans_le (V.period_le_shift n _)) he
  exact Legendre.EllipticMotion.of_same (H.omitsDisks C ha S hb' w) rfl

theorem integral_spectra_of_isotropic (hq : Isotropic (V.Q i))
    {A : ℂ → Mat 3} (C : Realization V A) (hA : LogarithmicEnds P A) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_isotropic hq (defaultMark P))

theorem realization_of_isotropic (hq : Isotropic (V.Q i)) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (omits_of_isotropic hq (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare

/-! ## Infinite meridian monodromy forces isotropy -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine PathCover RiemannCover.Inertia
open Infinitesimal.Equations.Filtered
variable {P : Finset ℂ} {V : Variation (model P) 3} {x : Space P}

theorem anisotropic_unipotent_eq_one (hn : ¬ Isotropic (V.Q x)) {g : RationalChange 3}
    (hg : g ∈ V.monodromyGroup x) (hu : IsNilpotent (g.l - 1)) : g = 1 := by
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.one_l]
  by_contra hd
  apply hn
  refine isotropic_of_unipotent ?_ hu hd
  obtain ⟨γ,rfl⟩ := hg
  exact V.transportChange_isometry γ

theorem anisotropic_meridian (hn : ¬ Isotropic (V.Q x)) {b : Place} {a : (model P).Loops x}
    (ha : Meridian b (planeLoops x a)) : ∃ m : ℕ, 0 < m ∧ (V.loopChange x a)^m = 1 := by
  let A := V.integerPiMatrices x a
  have hA : IsUnit A := (Group.isUnit a).map (V.integerPiMatrices x)
  obtain ⟨m,hm,he⟩ := (growth_of_meridian V ha).quasiUnipotent
    (hA.map (Int.castRingHom ℂ).mapMatrix) A rfl
  have hg : V.loopChange x a ∈ V.monodromyGroup x := by
    rw [←V.loopChange_top]
    exact ⟨a,Subgroup.mem_top _,rfl⟩
  refine ⟨m,hm,anisotropic_unipotent_eq_one hn ((V.monodromyGroup x).pow_mem hg m) ⟨3,?_⟩⟩
  rw [RationalChange.pow_l,Variation.loopChange_left (A:=ThreePointOptima.base P),←V.integerPiMatrices_cast]
  exact he

theorem omits_of_infinite_meridian {b : Place} {a : (model P).Loops x}
    (ha : Meridian b (planeLoops x a)) (hi : ∀ m : ℕ, 0 < m → (V.loopChange x a)^m ≠ 1)
    (w : punctured P) : OmitsDisks V w := by
  apply omits_of_isotropic (i:=x) _ w
  by_contra hn
  obtain ⟨m,hm,he⟩ := anisotropic_meridian hn ha
  exact hi m hm he

end
end ZilberPink.Fuchsian.SpinSquare
