import ZilberPink.HiggsScalarLogarithm
import ZilberPink.GaugeLineSteps

/-!
# Field derivations and invariant flags

A complex subspace stable under all field derivations
over the algebraic numbers is also stable under all
field automorphisms over the algebraic numbers.
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Set Matrix Fuchsian.FilteredLine
noncomputable section

variable {r : ℕ}

private def supp (v : Vec r) : Finset (Fin r) := Finset.univ.filter (fun i => v i ≠ 0)

private theorem mem_supp (v : Vec r) (i : Fin r) : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

theorem invariant_space (U : Submodule ℂ (Vec r))
    (hU : ∀ (δ : ArithmeticDerivation) v, v ∈ U → δ ∘ v ∈ U) (σ : ArithmeticAut) :
    ∀ v ∈ U, σ ∘ v ∈ U := by
  have h (n : ℕ) (v : Vec r) (hv : v ∈ U) (hs : (supp v).card ≤ n) : σ ∘ v ∈ U := by
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases he : ∃ w : Vec r, w ∈ U ∧ w ≠ 0 ∧ supp w ⊂ supp v
      · obtain ⟨w,hw,hn,hk⟩ := he
        have hw' := ih _ ((Finset.card_lt_card hk).trans_le hs) w hw le_rfl
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
        have hi' := hk.subset ((mem_supp _ _).mpr hi)
        let c := v i / w i
        let z := v - c • w
        have hz : supp z ⊂ supp v := by
          apply Finset.ssubset_iff_subset_ne.mpr
          constructor
          · intro j hj
            by_contra h
            have h₁ := not_ne_iff.mp (mt (mem_supp v j).mpr h)
            have h₂ := not_ne_iff.mp (mt (mem_supp w j).mpr (fun hu => h (hk.subset hu)))
            exact (mem_supp _ _).mp hj (by simp [z,h₁,h₂])
          intro hh
          have h₁ := (mem_supp z i).mp (hh.symm ▸ hi')
          exact h₁ (by simp [z,c,show w i ≠ 0 from hi])
        have hz' := ih _ ((Finset.card_lt_card hz).trans_le hs) z (U.sub_mem hv (U.smul_mem c hw)) le_rfl
        rw [show σ ∘ v = σ ∘ z + σ c • (σ ∘ w) by ext; simp [z]]
        exact U.add_mem hz' (U.smul_mem _ hw')
      by_cases hn : v = 0
      · rw [show σ ∘ v = 0 by ext; simp [hn]]
        exact U.zero_mem
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
      let w := (v i)⁻¹ • v
      have hw : w ∈ U := U.smul_mem _ hv
      have hh (δ : ArithmeticDerivation) : δ ∘ w = 0 := by
        by_contra h
        apply he
        refine ⟨δ ∘ w,hU δ w hw,h,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
        · intro j hj
          exact (mem_supp _ _).mpr fun hn => (mem_supp _ _).mp hj (by simp [w,hn])
        intro h
        exact (mem_supp _ _).mp (h.symm ▸ (mem_supp v i).mpr hi) (by simp [w,show v i ≠ 0 from hi])
      have hg (j) := σ.fix (detects (fun δ => congrFun (hh δ) j))
      have hk : σ ∘ v = σ (v i) • w := by
        ext j
        change σ (v j) = σ (v i) * w j
        rw [← hg j,← map_mul]
        exact congrArg σ (mul_inv_cancel_left₀ (show v i ≠ 0 from hi) _).symm
      rw [hk]
      exact U.smul_mem _ hw
  exact fun v hv => h _ v hv le_rfl

theorem mat_mulVec (δ : ArithmeticDerivation) (B : Mat r) (v : Vec r) :
    δ ∘ B.mulVec v = (δ.mat B).mulVec v + B.mulVec (δ ∘ v) := by
  ext i
  simp only [Function.comp_apply,Pi.add_apply,mulVec,dotProduct,map_sum,δ.leibniz,smul_eq_mul,mat,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem invariant_upper {a : Fin r → ℤ} {B : Mat r} (hd : B.det ≠ 0)
    (he : ∀ δ : ArithmeticDerivation, upper a (δ.logMatrix B)) (σ : ArithmeticAut) :
    upper a (σ.toRingHom.mapMatrix B * B⁻¹) := by
  have hu := isUnit_iff_ne_zero.mpr hd
  apply (upper_iff _).mpr
  intro p v hv
  let U := (stepSpace a 1 p).comap B.mulVecLin
  have hU (δ : ArithmeticDerivation) (w : Vec r) (hw : w ∈ U) : δ ∘ w ∈ U := by
    change B.mulVec w ∈ step a 1 p at hw
    have h₁ : δ ∘ B.mulVec w ∈ step a 1 p := by
      apply (coordinate_step _ _).mpr
      intro i hi
      rw [Function.comp_apply,(coordinate_step _ _).mp hw i hi,map_zero]
    have h₂ := (upper_iff _).mp (he δ) p hw
    change (δ.mat B * B⁻¹).mulVec (B.mulVec w) ∈ step a 1 p at h₂
    rw [mulVec_mulVec,mul_assoc,nonsing_inv_mul _ hu,mul_one] at h₂
    have hh := (stepSpace _ _ _).sub_mem h₁ h₂
    rw [mat_mulVec,add_sub_cancel_left] at hh
    exact hh
  let w := B⁻¹.mulVec v
  have hw : w ∈ U := by
    change B.mulVec (B⁻¹.mulVec v) ∈ step a 1 p
    rwa [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have hi := invariant_space U hU σ.symm w hw
  rw [← mulVec_mulVec,coordinate_step]
  intro i hj
  have hz := (coordinate_step _ _).mp hi i hj
  change B.mulVec (σ.symm ∘ w) i = 0 at hz
  have hg := congrArg σ hz
  change (B.map σ).mulVec w i = 0
  simpa only [mulVec,dotProduct,map_sum,map_mul,Function.comp_apply,σ.apply_symm_apply,map_zero,Matrix.map_apply] using hg

end
end ZilberPink.ArithmeticDerivation
