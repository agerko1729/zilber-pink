import ZilberPink.AdjointMeridianDyadic

/-! Normalized residue ranks bound the ordinary moved ranks from above. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open AffineLine Trace Arithmetic Fuchsian Fuchsian.ConjugateReturn Fuchsian.Infinitesimal
open Fuchsian.BoundaryFamily Fuchsian.Physical Fuchsian.RegularSingular Fuchsian.MeridianLimit
open RiemannCover.Inertia PlaneVariation PathCover LogDegree PlaneFlag
variable {P : Finset ℂ} {q : Pole P}

theorem rank_return_le_residue (q : Pole P) (R : Mat r) (c : ℂ) :
    (returnMatrix (fun z => z⁻¹ • (c • R)) (circle q) 1 - 1).rank ≤ R.rank := by
  let A := fun z : ℂ => z⁻¹ • (c • R)
  let γ := circle q
  have ha : AnalyticOnNhd ℂ A (punctured {0}) := fun z hz =>
    (analyticAt_id.inv (by simpa [punctured] using hz)).fun_smul analyticAt_const
  have hf (v : Vec r) (hv : R.mulVec v = 0) : (returnMatrix A γ 1).mulVec v = v := by
    let M : Mat r := fun i _ => v i
    have hM : R * M = 0 := Matrix.ext fun i _ => congrFun hv i
    have he : Along (LinearAt A) γ (fun _ => M) := fun _ =>
      ⟨fun _ => M,Eventually.of_forall fun t => (hasDerivAt_const t M).congr_deriv
        (by simp only [A,smul_mul_assoc,hM,smul_zero]),Eventually.of_forall fun _ => rfl⟩
    have ht : returnMatrix A γ 1 * M = M := by
      rw [returnMatrix_eq_transport ha,inv_one,one_mul,←move_mul,one_mul]
      exact (linearTable ha).endpoint he
    exact funext fun i => congrArg (fun J : Mat r => J i i) ht
  have h : (returnMatrix A γ 1 - 1).rank ≤ ((R+1)-1).rank := by
    apply rank_of_fixed
    intro v hv
    rw [add_mulVec,one_mulVec,add_eq_right] at hv
    exact hf v hv
  rwa [add_sub_cancel_right] at h

theorem rank_meridian_le_residue {V : Variation (model P) r} {A : ℂ → Mat r} (C : Realization V A)
    {d : Fin r → ℤ} {N : PolMat r} (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    {x : punctured P} {g : FundamentalGroup (punctured P) x} (hg : Meridian (place q) g) :
    (V.loopMatrices (classicalLine P) x g - 1).rank ≤ (Physical.residues P d N q).rank := by
  have ht := meridian_similar (fun _ hz => C.analytic_connection hz) (initial_det x C)
    hg (split_local h ha hn q) (unitSpectrum_factor h ha hn q)
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  rw [←hγ,returnRep_loop,initial,C.returnMatrix_eq_betti γ,hγ] at ht
  exact (rank_le ht).trans (rank_return_le_residue q _ _)

theorem arithmetic_of_residue_ranks {V : Variation (model P) r} {x : Space P}
    (D : V.MonodromySplit (smooth P) x) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    {A : ℂ → Mat D.s} (C : Realization D.moving.variation A) {d : Fin D.s → ℤ} {N : PolMat D.s}
    (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (hr : ∑ q, (Physical.residues P d N q).rank ≤ 2*D.s) :
    ArithmeticConnection V ∧ HasAdjoint hp hx D := by
  classical
  obtain ⟨b⟩ := Scott.exists_meridianCircuit (planePoint x)
  choose p he using pole_of_circuit b
  have hi : Injective p := fun i j hij => b.distinct (by rw [←he,←he,hij])
  apply arithmetic_and_adjoint D hp hx b
  calc
    _ ≤ ∑ i, (Physical.residues P d N (p i)).rank := Finset.sum_le_sum fun i _ =>
      rank_meridian_le_residue C h ha hn ((he i).symm ▸ b.meridian i)
    _ = ∑ q ∈ Finset.univ.image p, (Physical.residues P d N q).rank := by
      rw [Finset.sum_image hi.injOn]
    _ ≤ ∑ q, (Physical.residues P d N q).rank := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := hr

end
end ZilberPink.GroupRigidity
