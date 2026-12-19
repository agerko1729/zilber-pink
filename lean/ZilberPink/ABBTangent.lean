import ZilberPink.ABBMatrix
import ZilberPink.ZOComparisonPrime

/-!
# Low equations on tangent spaces of the same prime locus

Equations of either maximal system belong to the common
prime. Their derivatives constrain the tangent at the other
point, even before comparing the completed Jacobians there.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation PrimeChart Module MvPolynomial

variable {n b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (G : MaximalSystem L u y) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : N.prime =ᶠ[(L : Filter ℕ)] G.prime) {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)}

private theorem inf_le_kernel_rows {a : ℕ} (hz : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0)
    (w : ℕ → Vec n) (A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)) :
    zariskiTangent (N.prime a) (w a) ⊓ (systemAt A w a).mulVecLin.ker ≤
      (systemAt (N.rows A) w a).mulVecLin.ker := by
  rintro v ⟨hv,hw⟩
  change (systemAt A w a).mulVec v = 0 at hw
  change (systemAt (N.rows A) w a).mulVec v = 0
  ext i
  induction i using Fin.addCases with
  | left i =>
    by_cases hi : i ∈ N.s
    · have h := (mem_zariskiTangent _ _ _).mp hv _ ((N.chart a).row_mem hz hi)
      rw [differential] at h
      simpa only [Matrix.mulVec,dotProduct,systemAt,Matrix.map_apply,rows,Fin.append_left,if_pos hi,
        Pi.zero_apply,gradient] using h
    simp [Matrix.mulVec,dotProduct,systemAt,rows,hi]
  | right i =>
    simpa only [Fin.append_right,systemAt,Matrix.mulVec,dotProduct,Matrix.map_apply,rows,Pi.zero_apply]
      using congrFun hw i

include hu he

private theorem tangent_inf_le (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), finrank ℂ ↥(zariskiTangent (G.prime a) (y a) ⊓ (systemAt A y a).mulVecLin.ker) ≤
      finrank ℂ ↥(zariskiTangent (N.prime a) (x a) ⊓ (systemAt A x a).mulVecLin.ker) := by
  filter_upwards [N.finrank_kernel_eq G hu he (N.low_rows hu hA),N.system.zero,N.prime_tangent,he]
    with a h hz ht he
  rw [← he]
  apply (Submodule.finrank_mono (N.inf_le_kernel_rows hz y A)).trans
  rw [← h]
  apply Submodule.finrank_mono
  intro v hv
  obtain ⟨hv,hw⟩ := N.kernel_rows hv
  exact ⟨(mem_zariskiTangent _ _ _).mpr ((ht v).mp hv),hw⟩

theorem tangent_inf_eq (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), finrank ℂ ↥(zariskiTangent (N.prime a) (x a) ⊓ (systemAt A x a).mulVecLin.ker) =
      finrank ℂ ↥(zariskiTangent (G.prime a) (y a) ⊓ (systemAt A y a).mulVecLin.ker) := by
  filter_upwards [N.tangent_inf_le G hu he hA,G.tangent_inf_le N hu he.symm hA] with a h h'
  exact le_antisymm h' h

theorem finrank_tangent_eq :
    ∀ᶠ a in (L : Filter ℕ), finrank ℂ (zariskiTangent (N.prime a) (x a)) =
      finrank ℂ (zariskiTangent (G.prime a) (y a)) := by
  let A : ℕ → Matrix (Fin 0) (Fin n) (JetRing n) := 0
  have hA : LowMatrix L u A := lowMatrix_of_entries hu fun i => i.elim0
  have h (z : ℕ → Vec n) (a : ℕ) : (systemAt A z a).mulVecLin.ker = ⊤ :=
    top_unique fun _ _ => LinearMap.mem_ker.mpr (Subsingleton.elim ..)
  filter_upwards [N.tangent_inf_eq G hu he hA] with a ha
  rwa [h,h,inf_top_eq,inf_top_eq] at ha

end ZilberPink.Precision.Locus.MaximalSystem
