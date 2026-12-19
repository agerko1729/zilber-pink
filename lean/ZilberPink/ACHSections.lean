import ZilberPink.ACHWeight

/-!
# Holomorphic bases for the extended filtration steps
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r k : ℕ} {a : Fin r → ℤ} {p : ℤ} {B : ℂ → Mat r} {e : Rows r k}

def Section (a : Fin r → ℤ) (B : ℂ → Mat r) (p : ℤ) (s : ℂ → Vec r) : Prop :=
  AnalyticAt ℂ s 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), s t ∈ step a (B t) p

private theorem column_step (he : Select a p e) (T : Mat r) (A : Mat k) (j : Fin k) :
    (columns e T * A).col j ∈ step a T p := by
  let X := columns e 1 * A
  have ht : columns e T * A = T * X := by
    unfold X
    rw [← Matrix.mul_assoc,← columns_mul,mul_one]
  rw [ht]
  refine ⟨X.col j,fun i hi => ?_,rfl⟩
  change (∑ l, (1:Mat r) i (e l) * A l j) = 0
  refine Finset.sum_eq_zero fun l _ => ?_
  have hn : i ≠ e l := fun h => hi ((he.range i).mp ⟨l,h.symm⟩)
  simp [hn]

theorem Select.exists_sections (he : Select a p e) {g : ℂ → Rows r k → ℂ}
    (hg : AnalyticAt ℂ g 0) (hn : g 0 ≠ 0)
    (hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g t = c • wedge e (B t)) :
    ∃ s : Fin k → ℂ → Vec r, (∀ i, Section a B p (s i)) ∧ LinearIndependent ℂ (fun i => s i 0) := by
  obtain ⟨q,hq⟩ : ∃ q, g 0 q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let A : ℂ → Matrix (Fin r) (Fin k) ℂ := fun t i j => g t (Function.update q j i) / g t q
  have ha (i j) : AnalyticAt ℂ (fun t => A t i j) 0 :=
    (analyticAt_pi_iff.mp hg _).div (analyticAt_pi_iff.mp hg q) hq
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), A t = columns e (B t) * ((columns e (B t)).submatrix q id)⁻¹ ∧
      ((columns e (B t)).submatrix q id).det ≠ 0 := by
    filter_upwards [hv,((analyticAt_pi_iff.mp hg q).continuousAt.eventually_ne hq).filter_mono nhdsWithin_le_nhds]
      with t ht hne
    obtain ⟨c,hc,hv⟩ := ht
    constructor
    · ext i j
      rw [normalized_entry]
      simp only [A,hv,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc,wedge]
    change wedge e (B t) q ≠ 0
    intro hz
    simp [hv,hz] at hne
  have hnorm : (A 0).submatrix q id = 1 := by
    ext i j
    change A 0 (q i) j = (1:Mat k) i j
    by_contra hn'
    obtain ⟨t,ht,hne⟩ := (hh.and (((ha (q i) j).continuousAt.eventually_ne hn').filter_mono nhdsWithin_le_nhds)).exists
    apply hne
    rw [ht.1]
    exact congrArg (fun T : Mat k => T i j) (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.2))
  refine ⟨fun i t => (A t).col i,fun i => ⟨analyticAt_pi_iff.mpr fun j => ha j i,?_⟩,?_⟩
  · filter_upwards [hh] with t ht
    rw [ht.1]
    exact column_step he _ _ _
  let L : Vec r →ₗ[ℂ] Vec k :=
    { toFun := fun v => v ∘ q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp L
  change LinearIndependent ℂ ((A 0).submatrix q id).col
  rw [hnorm]
  exact linearIndependent_cols_of_det_ne_zero (by simp)

theorem Select.card_le (he : Select a p e) {S : Finset (Fin r)} (h : ∀ i ∈ S, p ≤ a i) :
    S.card ≤ k := by
  have hh : S ⊆ Finset.univ.image e := by
    intro i hi
    obtain ⟨j,hj⟩ := (he.range i).mpr (h i hi)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  simpa using (Finset.card_le_card hh).trans Finset.card_image_le

end ZilberPink.Coordinates.HodgeMinors
