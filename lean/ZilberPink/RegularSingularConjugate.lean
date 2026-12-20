import ZilberPink.RegularSingularMeridian
import ZilberPink.MeridianLimitConjugate

/-! Coefficient conjugation preserves the entire similarity class of each ordinary meridian return. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn BoundaryFamily MeridianLimit

variable {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

theorem unitSpectrum_factor (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (q : Pole P) : UnitSpectrum (factor q • Physical.residues P d N q) := by
  cases q with
  | some z =>
    obtain ⟨U,hU,he⟩ := Physical.finite_residue ha z.property (h.finite _ z.property)
    change UnitSpectrum ((poles (P.erase z.val) z.val)⁻¹ • evaluate N z.val)
    rwa [he,inv_smul_smul₀ ((poles_ne_zero _ _).mpr (by simp))]
  | none =>
    change UnitSpectrum ((-1 : ℂ) • (top d (P.card-1) N - indices d))
    rw [neg_one_smul,neg_sub]
    exact infinity_residue ha hn h

variable {V : Variation (model P) r} (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) {q : Pole P}
    {g : FundamentalGroup (punctured P) x}

theorem split_meridian_similar (hg : Meridian (place q) g) (hn : NormalSplit P A d) :
    Similar (conjugateRep x C σ hp ha g) (V.loopMatrices (classicalLine P) x g) := by
  obtain ⟨N,hN,hd⟩ := exists_clears hn.fitted
  have hU := split_local hn hN hd q
  have hW := split_local (hn.conjugate hp σ) (clears_map hN hp σ) (profile_map hd σ) q
  have hr := unitSpectrum_factor hn hN hd q
  have hs := unitSpectrum_factor (hn.conjugate hp σ) (clears_map hN hp σ) (profile_map hd σ) q
  rw [conjugateRep,←IntegralSystem.betti_eq x C hp ha,IntegralSystem.betti]
  exact (meridian_similar _ _ hg hW hs).trans
    ((similar_residue ((similar_map hn hN hd hp σ q).smul (factor q))).trans
      (meridian_similar (fun _ ht => C.analytic_connection ht) (initial_det x C) hg hU hr).symm)

theorem conjugate_meridian_similar (hx : IsAlgebraic ℚ x.val) (hg : Meridian (place q) g) :
    Similar (conjugateRep x C σ hp ha g) (V.loopMatrices (classicalLine P) x g) := by
  obtain ⟨S⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let D := Global.realization S.frame
  have hn := normalSplit_of_splitting S
  have hb := hn.fitted.logarithmicEnds
  rw [conjugateRep_eq x C D σ hp ha hb hx]
  exact split_meridian_similar x D σ hp hb hg hn

end
end ZilberPink.Fuchsian.RegularSingular
