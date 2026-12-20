import ZilberPink.MeridianLimitResidue
import ZilberPink.ConjugateTannakaSystem
import ZilberPink.ConjugateMovingBetti

/-!
# Invariance of ordinary local monodromy observables under coefficient conjugation
-/

namespace ZilberPink.Fuchsian.MeridianLimit

open Matrix Filter Coordinates PlaneVariation LogDegree Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (D : Realization V B) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (hb : LogarithmicEnds P B)
    (hx : IsAlgebraic ℚ x.val)

include hx in
theorem conjugateRep_eq : conjugateRep x C σ hp ha = conjugateRep x D σ hp hb := by
  apply MonoidHom.ext
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [conjugateRep,conjugateRep,returnRep_loop,returnRep_loop]
  let K : Space P → Mat r := fun _ => 1
  have h : Retract.Flat V V K := fun t => (V.openPatch _ _ (V.covers t)).mono
    fun y hy => ⟨hy,hy,by simp only [K,mul_one,one_mul]⟩
  have ht := loop_flat x C D σ hp ha hb hx h γ
  change loop x D σ γ * σ.toRingHom.mapMatrix 1 = σ.toRingHom.mapMatrix 1 * loop x C σ γ at ht
  rw [map_one,mul_one,one_mul] at ht
  exact ht.symm

variable {f : Mat r → ℂ} (h : Invariant f) {q : Pole P}

include h in
theorem Invariant.similar_residue {U W : Mat r} (hs : Similar U W) :
    f (returnMatrix (fun z => z⁻¹ • W) (circle q) 1) = f (returnMatrix (fun z => z⁻¹ • U) (circle q) 1) := by
  obtain ⟨T,ht,he⟩ := hs
  have hu (J : Mat r) : AnalyticOnNhd ℂ (fun z : ℂ => z⁻¹ • J) (punctured {0}) :=
    fun z hz => (analyticAt_id.inv (by simpa [punctured] using hz)).fun_smul analyticAt_const
  refine h.change (circle q) (circle q) (g:=id) (K:=fun _ => T) (hu U)
    (fun t => hu W _ (circle q t).property) (fun _ => analyticAt_id) (fun _ => rfl) ?_ ht
  exact fun _ => Eventually.of_forall fun z =>
    (hasDerivAt_const z T).congr_deriv (by simp [pull,he])

include h in
theorem Invariant.split_conjugate {g : FundamentalGroup (punctured P) x} (hg : Meridian (place q) g)
    {d : Fin r → ℤ} (hn : NormalSplit P A d) :
    f (conjugateRep x C σ hp ha g) = f (V.loopMatrices (classicalLine P) x g) := by
  obtain ⟨N,hN,hd⟩ := exists_clears hn.fitted
  have hU := split_local hn hN hd q
  have hW := split_local (hn.conjugate hp σ) (clears_map hN hp σ) (profile_map hd σ) q
  rw [conjugateRep,← IntegralSystem.betti_eq x C hp ha,IntegralSystem.betti]
  rw [h.meridian _ _ hg hW]
  exact (h.similar_residue ((similar_map hn hN hd hp σ q).smul (factor q))).trans
    (h.meridian (fun _ ht => C.analytic_connection ht) (initial_det x C) hg hU).symm

include hx h in
theorem Invariant.conjugate {g : FundamentalGroup (punctured P) x} (hg : Meridian (place q) g) :
    f (conjugateRep x C σ hp ha g) = f (V.loopMatrices (classicalLine P) x g) := by
  obtain ⟨S⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let D := Global.realization S.frame
  have hn := normalSplit_of_splitting S
  have hb := hn.fitted.logarithmicEnds
  rw [conjugateRep_eq x C D σ hp ha hb hx]
  exact h.split_conjugate x D σ hp hb hg hn

end
end ZilberPink.Fuchsian.MeridianLimit
