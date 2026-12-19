import ZilberPink.CuspEquationsData
import ZilberPink.MRSpan
import ZilberPink.FaceGrowthFunctor

/-! # Transporting the face filtrations through a rational change of basis -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix WeightEstimate NormedSpace

variable {r k : ℕ} {N : Fin k → Mat r} (e : RationalChange r)

theorem generator_change (z : Vec k) : generator (e.act ∘ N) z = e.act (generator N z) := by
  simp only [generator,Function.comp_apply,RationalChange.act,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

theorem change_mul (A : Mat r) : e.act A * e.l = e.l * A := by
  rw [RationalChange.act,mul_assoc,e.vl,mul_one]

open scoped Matrix.Norms.Frobenius in
theorem change_exp (A : Mat r) : exp (e.act A) = e.act (exp A) := by
  have h : SemiconjBy e.l A (e.act A) := (change_mul e A).symm
  have he : e.l * exp A = exp (e.act A) * e.l := h.exp_right
  change exp (e.act A) = e.l * exp A * e.v
  rw [he,mul_assoc,e.lv,mul_one]

theorem Logs.change (hn : Logs N) : Logs (e.act ∘ N) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨l,hl⟩ := hn.nilp i
    let f : Mat r →* Mat r := ⟨⟨e.act,e.act_one⟩,e.act_mul⟩
    refine ⟨l,?_⟩
    change (f (N i))^l = _
    rw [← map_pow,hl]
    exact (by simp [f,RationalChange.act])
  · intro i σ
    have ha : σ.mapMatrix e.l = e.l := e.map_l_aut σ
    have hb : σ.mapMatrix e.v = e.v := e.reverse.map_l_aut σ
    simp only [Function.comp_apply,RationalChange.act,map_mul,hn.rational,ha,hb]
  intro i j
  change e.act (N i) * e.act (N j) = e.act (N j) * e.act (N i)
  rw [← e.act_mul,← e.act_mul,(hn.commute i j).eq]

theorem change_level {A B : Mat r} (D : Chains A) (E : Chains B) (he : B = e.act A) (j : ℤ) (v : Vec r) :
    v ∈ E.level j ↔ e.v.mulVec v ∈ D.level j := by
  have h : A = e.reverse.act B := by rw [he,e.reverse_act]
  have hs (C F : Mat r) (e : RationalChange r) (he : F = e.act C) (u : Vec r) :
      e.l.mulVecLin (C.mulVec u) = (1:ℂ) • F.mulVec (e.l.mulVecLin u) := by
    simp only [one_smul,mulVecLin_apply,mulVec_mulVec,he,change_mul]
  refine ⟨fun hv => E.preserves_level D _ one_ne_zero (hs _ _ e.reverse h) j hv,fun hv => ?_⟩
  have he' := D.preserves_level E _ one_ne_zero (hs _ _ e he) j hv
  simpa only [mulVecLin_apply,mulVec_mulVec,e.lv,one_mulVec] using he'

theorem CommonWeights.change {D : Chains (generator N (index 1))} (hc : CommonWeights N D) (hn : Logs N)
    (E : Chains (generator (e.act ∘ N) (index 1))) : CommonWeights (e.act ∘ N) E := by
  intro I hi
  obtain ⟨A,hA⟩ := hc I hi
  have he := hn.change e
  obtain ⟨B⟩ := exists_chains (he.rational_ray (faceIndex I)) (nilpotent_generator he.commute he.nilp _)
  refine ⟨B,fun j => ?_⟩
  ext v
  have hf := change_level e A B (generator_change e _) j v
  rw [hA] at hf
  exact hf.trans (change_level e D E (generator_change e _) j v).symm

end ZilberPink.Coordinates.JointCusp
