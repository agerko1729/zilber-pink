import ZilberPink.MovingPuncturesDifferential
import ZilberPink.ConjugateClosureFixed
import ZilberPink.ReturnTraceCommutant

/-!
# Comparing tensor invariants across two differently punctured planes
-/

namespace ZilberPink.Fuchsian.TensorAction

open Matrix Filter Coordinates PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r s : ℕ} {A : ℂ → Mat r} {x : punctured P} {L : Mat r}

private theorem zero_ends : LogarithmicEnds P (fun _ => (0 : Mat s)) := by
  have h (p) : LogFrameAt (fun _ => (0 : Mat s)) p :=
    logFrameAt_of_bound (K:=0) (Eventually.of_forall fun _ => by simp)
  have he : atInfinity (fun _ => (0 : Mat s)) = fun _ => 0 := by funext z;simp [atInfinity]
  exact ⟨fun p _ => h p,he.symm ▸ h 0⟩

private theorem zero_returns (γ : Path x x) : returnMatrix (fun _ => (0 : Mat s)) γ 1 = 1 := by
  have h : Along (LinearAt (fun _ => (0 : Mat s))) γ (fun _ => 1) := by
    intro t
    refine ⟨fun _ => 1,Eventually.of_forall fun z => ?_,Eventually.of_forall fun _ => rfl⟩
    simpa only [LinearAt,zero_mul] using hasDerivAt_const z (1 : Mat s)
  rw [returnMatrix_eq (fun _ => analyticAt_const) h rfl,inv_one,one_mul]

theorem preserves_moving_matrix (D : TensorAction r s)
    (hL : L.det ≠ 0) (ha : AnalyticOnNhd ℂ A (punctured P)) (he : LogarithmicEnds P A) (σ : ArithmeticAut)
    {Q : Finset ℂ} {y : punctured Q} (hQ : P.image σ ⊆ Q) (hy : σ x.val = y.val)
    (hb : AnalyticOnNhd ℂ (conjugate σ A) (punctured Q)) (M : Mat s)
    (h : ∀ γ : Path x x, D.F (returnMatrix A γ L) * M = M) (γ : Path y y) :
    D.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix L)) * σ.toRingHom.mapMatrix M = σ.toRingHom.mapMatrix M := by
  have h₁ : (1 : Mat s).det ≠ 0 := by simp
  have hh : AnalyticOnNhd ℂ (fun _ => (0 : Mat s)) (punctured P) := fun _ _ => analyticAt_const
  have hs : Generates (Set.univ : Set (Path x x)) := by
    obtain ⟨S,_,hs⟩ := exists_generating_loops P x
    exact top_unique (hs.ge.trans (Submonoid.closure_mono (Set.image_mono (Set.subset_univ _))))
  obtain ⟨G,hG,h₀⟩ := (hs.intertwines_iff_horizontal hh (D.coeff ha) h₁ (D.det_ne hL) M).mp (by
    intro δ _
    rw [D.returns ha δ hL,h δ,zero_returns,mul_one])
  have hH := hG.conjugate_moving (hG.regular_of_logarithmicEnds zero_ends (D.ends he)) σ hQ
  have hz : conjugate σ (fun _ => (0 : Mat s)) = fun _ => 0 := funext fun _ => map_zero σ.toRingHom.mapMatrix
  rw [hz,D.acted] at hH
  have hv : conjugate σ G y.val = D.F (σ.toRingHom.mapMatrix L) * σ.toRingHom.mapMatrix M * (1 : Mat s)⁻¹ := by
    rw [← hy,conjugate_apply,h₀,inv_one,mul_one,map_mul,D.map,mul_one]
  have hN : (σ.toRingHom.mapMatrix L).det ≠ 0 := by rw [← RingHom.map_det];exact (map_ne_zero σ).mpr hL
  have ht : Generates (Set.univ : Set (Path y y)) := by
    obtain ⟨S,_,hs⟩ := exists_generating_loops Q y
    exact top_unique (hs.ge.trans (Submonoid.closure_mono (Set.image_mono (Set.subset_univ _))))
  have hq : AnalyticOnNhd ℂ (fun _ => (0 : Mat s)) (punctured Q) := fun _ _ => analyticAt_const
  have hk := (ht.intertwines_iff_horizontal hq (D.coeff hb) h₁ (D.det_ne hN) (σ.toRingHom.mapMatrix M)).mpr
    ⟨_,hH,hv⟩ γ (Set.mem_univ _)
  rwa [D.returns hb γ hN,zero_returns,mul_one] at hk

theorem preserves_moving (D : TensorAction r s)
    (hL : L.det ≠ 0) (ha : AnalyticOnNhd ℂ A (punctured P)) (he : LogarithmicEnds P A) (σ : ArithmeticAut)
    {Q : Finset ℂ} {y : punctured Q} (hQ : P.image σ ⊆ Q) (hy : σ x.val = y.val)
    (hb : AnalyticOnNhd ℂ (conjugate σ A) (punctured Q)) (v : Vec s)
    (h : ∀ γ : Path x x, (D.F (returnMatrix A γ L)).mulVec v = v) (γ : Path y y) :
    (D.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix L))).mulVec (σ ∘ v) = σ ∘ v := by
  let M : Mat s := fun i _ => v i
  have hM (δ : Path x x) : D.F (returnMatrix A δ L) * M = M := Matrix.ext fun i _ => congrFun (h δ) i
  have h' := D.preserves_moving_matrix hL ha he σ hQ hy hb M hM γ
  exact funext fun i => congrArg (fun X : Mat s => X i i) h'

end
end ZilberPink.Fuchsian.TensorAction
