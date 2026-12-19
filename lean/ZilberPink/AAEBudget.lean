import ZilberPink.AAEDet
import ZilberPink.ZOResidue

/-!
# Uniform transfer of equations for a specified subpower budget
-/

namespace ZilberPink.Precision

open Filter Coordinates Separation MvPolynomial

variable {n : ℕ} {L : Ultrafilter ℕ} {u b : ℕ → ℕ} {x : ℕ → Vec n}

theorem Locus.MaximalSystem.all_tests (A : Locus.MaximalSystem L u x)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hb : Subpower L b u) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ tests (Fin n) (b a), eval (x a) q = 0 → q ∈ (A.prime a).asIdeal := by
  classical
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  let S := fun a q => q ∈ tests (Fin n) (b a) ∧ eval (x a) q = 0 ∧ q ∉ (A.prime a).asIdeal
  let q := fun a => if h : ∃ p, S a p then h.choose else 0
  have ht : ∀ᶠ a in (L : Filter ℕ), S a (q a) := by
    filter_upwards [hh] with a ha
    have h : ∃ p, S a p := ha
    simpa only [q,dif_pos h] using h.choose_spec
  have hq : LowHeight L u q := ⟨b,b,b,hb,hb,hb,ht.mono fun _ h => h.1⟩
  obtain ⟨_,h,h'⟩ := (ht.and ((A.low_iff hu hq).mpr (ht.mono fun _ h => h.2.1))).exists
  exact h.2.2 h'

def projectionCost (n B : ℕ) := B + 3 * minorCost n B (2*B+1)

theorem subpower_projectionCost (hu : Tendsto u (L : Filter ℕ) atTop) (hb : Subpower L b u) :
    Subpower L (fun a => projectionCost n (b a)) u := by
  have h := ((subpower_const hu 2).mul hb).add hu (subpower_const hu 1)
  exact hb.add hu ((subpower_const hu 3).mul
    (h.mul ((hb.add hu ((hb.add hu (subpower_const hu 1)).pow n)).add hu h)))

theorem determinant_test {K : CoeffField} [NumberField K] {B D k : ℕ} (hk : k ≤ 2*B+1)
    (hr : Module.finrank ℚ K ≤ B) (hD : 0 < D) (hd : D ≤ 2^B)
    (A : Matrix (Fin k) (Fin k) (JetRing n))
    (hA : ∀ i j, (A i j).totalDegree ≤ B ∧ ClearPoly K D B (A i j)) :
    A.det ∈ tests (Fin n) (projectionCost n B) := by
  let H := minorCost n B (2*B+1)
  have hH : minorCost n B k ≤ H := by unfold H minorCost; gcongr
  have hb : k*B ≤ H := (Nat.mul_le_mul_left k (show B ≤ B + (B+1)^n + k by omega)).trans hH
  have ht : D^k ≤ 2^H := by
    refine (Nat.pow_le_pow_left hd k).trans ?_
    rw [← pow_mul,Nat.mul_comm B k]
    exact Nat.pow_le_pow_right (by decide) hb
  obtain ⟨hg,hc⟩ := ClearPoly.determinant A hA
  obtain ⟨q,hq,he,hc⟩ := (hc.mono hH).exists_preimage (pow_pos hD _) ht
  change A.det ∈ tests (Fin n) (B+3*H)
  exact ⟨K,inferInstance,inferInstance,algebraMap K ℂ,q,by omega,by omega,hc.mono (by omega),hq⟩

end ZilberPink.Precision
