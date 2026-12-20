import ZilberPink.ConjugateClosureEnds
import ZilberPink.ReturnTraceCommutant

/-!
# Transporting horizontal tensor invariants to conjugate equations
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

theorem preserves_matrix (D : TensorAction r s) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val)
    (hL : L.det ≠ 0) (ha : AnalyticOnNhd ℂ A (punctured P)) (he : LogarithmicEnds P A) (σ : ArithmeticAut)
    (hb : AnalyticOnNhd ℂ (conjugate σ A) (punctured P)) (M : Mat s)
    (h : ∀ γ : Path x x, D.F (returnMatrix A γ L) * M = M) (γ : Path x x) :
    D.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix L)) * σ.toRingHom.mapMatrix M = σ.toRingHom.mapMatrix M := by
  have h₁ : (1 : Mat s).det ≠ 0 := by simp
  have hh : AnalyticOnNhd ℂ (fun _ => (0 : Mat s)) (punctured P) := fun _ _ => analyticAt_const
  have hs : Generates (Set.univ : Set (Path x x)) := by
    obtain ⟨S,_,hs⟩ := exists_generating_loops P x
    exact top_unique (hs.ge.trans (Submonoid.closure_mono (Set.image_mono (Set.subset_univ _))))
  obtain ⟨G,hG,h₀⟩ := (hs.intertwines_iff_horizontal hh (D.coeff ha) h₁ (D.det_ne hL) M).mp (by
    intro δ _
    rw [D.returns ha δ hL,h δ,zero_returns,mul_one])
  have hH := hG.conjugated (hG.regular_of_logarithmicEnds zero_ends (D.ends he)) hp σ
  have hz : conjugate σ (fun _ => (0 : Mat s)) = fun _ => 0 := funext fun _ => map_zero σ.toRingHom.mapMatrix
  rw [hz,D.acted] at hH
  have hv : conjugate σ G x.val = D.F (σ.toRingHom.mapMatrix L) * σ.toRingHom.mapMatrix M * (1 : Mat s)⁻¹ := by
    rw [conjugate,ArithmeticAut.fix σ.symm hx,h₀,inv_one,mul_one,map_mul,D.map,mul_one]
  have hN : (σ.toRingHom.mapMatrix L).det ≠ 0 := by rw [← RingHom.map_det];exact (map_ne_zero σ).mpr hL
  have hk := (hs.intertwines_iff_horizontal hh (D.coeff hb) h₁ (D.det_ne hN) (σ.toRingHom.mapMatrix M)).mpr
    ⟨_,hH,hv⟩ γ (Set.mem_univ _)
  rwa [D.returns hb γ hN,zero_returns,mul_one] at hk

theorem preserves (D : TensorAction r s) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val)
    (hL : L.det ≠ 0) (ha : AnalyticOnNhd ℂ A (punctured P)) (he : LogarithmicEnds P A) (σ : ArithmeticAut)
    (hb : AnalyticOnNhd ℂ (conjugate σ A) (punctured P)) (v : Vec s)
    (h : ∀ γ : Path x x, (D.F (returnMatrix A γ L)).mulVec v = v) (γ : Path x x) :
    (D.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix L))).mulVec (σ ∘ v) = σ ∘ v := by
  let M : Mat s := fun i _ => v i
  have hM (δ : Path x x) : D.F (returnMatrix A δ L) * M = M := Matrix.ext fun i _ => congrFun (h δ) i
  have h' := D.preserves_matrix hp hx hL ha he σ hb M hM γ
  exact funext fun i => congrArg (fun X : Mat s => X i i) h'

end
end ZilberPink.Fuchsian.TensorAction
