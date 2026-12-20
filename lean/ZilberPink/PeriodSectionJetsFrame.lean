import ZilberPink.PeriodSectionJetsConjugate

/-!
# Adapted and split frames of the same filtered connection
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag DiskFlow
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P S : Finset ℂ} {a : Fin r → ℤ} {A B T W : ℂ → Mat r} {U V : Data r} {b d : ℕ}

structure Frame (P : Finset ℂ) (A : ℂ → Mat r) (U : Data r) (b : ℕ) where
  Q : PolMat r
  R : PolMat r
  hQ : DegreeLE Q b
  hR : DegreeLE R (r*b)
  forward : Horizontal P (U none) A (evaluate Q)
  backward : Horizontal P A (U none) (evaluate R)
  left : ∀ z, evaluate R z * evaluate Q z = 1
  right : ∀ z, evaluate Q z * evaluate R z = 1

variable (D : Frame P A U b)

def Frame.mark (T : ℂ → Mat r) (z : ℂ) := T z * evaluate D.R z

def Frame.acted (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Frame P (conjugate σ A) (act U σ) b where
  Q := mapPol σ D.Q
  R := mapPol σ D.R
  hQ := map_degree σ D.hQ
  hR := map_degree σ D.hR
  forward := by
    rw [eval_mapPol]
    exact D.forward.conjugated (regular_polynomial _) hp σ
  backward := by
    rw [eval_mapPol]
    exact D.backward.conjugated (regular_polynomial _) hp σ
  left z := by rw [eval_mapPol,eval_mapPol,conjugate,conjugate,← map_mul,D.left,map_one]
  right z := by rw [eval_mapPol,eval_mapPol,conjugate,conjugate,← map_mul,D.right,map_one]

theorem Frame.mark_acted (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) (T : ℂ → Mat r) :
    (D.acted hp σ).mark (conjugate σ T) = conjugate σ (D.mark T) := by
  funext z
  change conjugate σ T z * evaluate (mapPol σ D.R) z = _
  rw [eval_mapPol]
  exact (congrFun (conjugate_mul σ T (evaluate D.R)) z).symm

theorem Frame.compare (E : Frame P B V b) (hs : ∀ z ∈ S, z ∉ P)
    (hd : ∀ i j, a i - a j ≤ d) (hw : ∀ z ∈ S, (W z).det ≠ 0)
    (he : space S a A (D.mark T) ≤ space S a B (E.mark W)) :
    ∃ L : PolMat r, DegreeLE L (d+(r+1)*b) ∧ ∀ z ∈ S,
      Between (U none) (V none) (evaluate L) z ∧ W z * evaluate L z = T z := by
  have hn (z) (hz : z ∈ S) : (E.mark W z).det ≠ 0 := by
    rw [mark,det_mul]
    exact mul_ne_zero (hw z hz) (det_ne_zero_of_right_inverse (E.left z))
  obtain ⟨Q,hQ,h⟩ := comparison_of_space_le hn he
  refine ⟨E.R*Q*D.Q,((E.hR.mul (degreeLE hd hQ)).mul D.hQ).mono (le_of_eq (by ring)),fun z hz => ?_⟩
  have hh : evaluate (E.R*Q*D.Q) = (fun z => evaluate E.R z * evaluate Q z * evaluate D.Q z) :=
    funext fun t => by rw [evaluate_mul,evaluate_mul]
  rw [hh]
  refine ⟨between_mul (between_mul (E.backward z (hs z hz)) (h z hz).1) (D.forward z (hs z hz)),?_⟩
  rw [← mul_assoc,← mul_assoc]
  change E.mark W z * evaluate Q z * evaluate D.Q z = T z
  rw [(h z hz).2,mark,mul_assoc,D.left,mul_one]

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
