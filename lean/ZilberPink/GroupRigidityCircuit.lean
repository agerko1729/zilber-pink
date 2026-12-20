import ZilberPink.GroupRigidityCocycle
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Locally inner cocycles are globally inner at equality in Scott's inequality. -/

namespace ZilberPink.Scott

open Matrix Set Module
noncomputable section

variable {K G : Type} [Field K] [Group G] {r n : ℕ} {a : Fin n → G}
local notation "W" => (Fin r → K)

theorem Circuit.coboundary (c : Circuit a) (ρ : G →* Mat K r)
    (u : G → W) (hu : ∀ g h, u (g*h) = u g + (ρ g).mulVec (u h))
    (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0)
    (hd : ∀ f : W →ₗ[K] K, (∀ g x, f ((ρ g).mulVec x) = f x) → f = 0)
    (hr : ∑ i, (ρ (a i)-1).rank ≤ 2*r) (hl : ∀ i, ∃ x, u (a i) = x - (ρ (a i)).mulVec x) :
    ∃ x, ∀ g, u g = x - (ρ g).mulVec x := by
  let T := fun i => ρ (c.stops i)
  let D := fun i : Fin n => T i.succ - T i.castSucc
  let v := fun i : Fin n => u (c.stops i.castSucc) - u (c.stops i.succ)
  have hz (x : W) : ∑ i, (D i).mulVecLin x = 0 := by
    simp only [D,mulVecLin_apply,sub_mulVec]
    exact sum_steps (fun i => (T i).mulVec x) (by simp [T,c.start,c.finish])
  have hfixed (x : W) (he : ∀ i, (D i).mulVecLin x = 0) : x = 0 := by
    have ht (i) : (T i).mulVec x = x := by
      have hi := constant_steps (fun i => (T i).mulVec x) (by simpa [D,sub_mulVec,sub_eq_zero] using he) i
      simpa [T,c.start] using hi
    apply hk x
    apply c.everywhere (p:=fun g => (ρ g).mulVec x = x) ht
    · intro g h hg hh
      rw [map_mul,←mulVec_mulVec,hh,hg]
    intro g hg
    nth_rw 1 [←hg]
    rw [mulVec_mulVec,←map_mul,inv_mul_cancel,map_one,one_mulVec]
  have hdual (f : W →ₗ[K] K) (he : ∀ i x, f ((D i).mulVecLin x) = 0) : f = 0 := by
    apply hd f
    refine c.everywhere (p:=fun g => ∀ x, f ((ρ g).mulVec x) = f x)
      (fun i x => ?_) (fun g h hg hh x => ?_) (fun g hg x => ?_)
    · have ht := constant_steps (fun i => f ((T i).mulVec x)) (fun j => by
        simpa [D,sub_mulVec,sub_eq_zero] using he j x) i
      simpa [T,c.start] using ht
    · rw [map_mul,←mulVec_mulVec,hg,hh]
    rw [←hg ((ρ g⁻¹).mulVec x),mulVec_mulVec,←map_mul,mul_inv_cancel,map_one,one_mulVec]
  have hr' : ∑ i, finrank K (D i).mulVecLin.range ≤ 2 * finrank K W := by
    rw [finrank_pi,Fintype.card_fin]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hr
    change (D i).rank ≤ _
    rcases c.step i with h|h
    · rw [show D i = T i.castSucc * (ρ (a i)-1) by simp [D,T,h,mul_sub]]
      exact rank_mul_le_right _ _
    rw [show D i = -(T i.succ) * (ρ (a i)-1) by simp [D,T,h,neg_mul,mul_sub];abel]
    exact rank_mul_le_right _ _
  have hv (i) : v i ∈ (D i).mulVecLin.range := by
    obtain ⟨x,hx⟩ := hl i
    refine ⟨x,?_⟩
    rcases c.step i with h|h <;>
      simp only [D,T,v,h,hu,hx,map_mul,mulVecLin_apply,sub_mulVec,mulVec_sub,mulVec_mulVec] <;> abel
  have hv' : ∑ i, v i = 0 := by
    have hh := sum_steps (fun i => u (c.stops i)) (by simp [c.start,c.finish])
    rw [Finset.sum_sub_distrib,sub_eq_zero] at hh
    simpa only [v,Finset.sum_sub_distrib,sub_eq_zero] using hh.symm
  obtain ⟨x,hx⟩ := solve_changes (fun i => (D i).mulVecLin) hz hfixed hdual hr' v hv hv'
  refine ⟨x,c.eq_of_stops ρ u hu x fun i => ?_⟩
  have ht := constant_steps (fun i => u (c.stops i) + (T i).mulVec x) (fun j => by
    have he := hx j
    simp only [D,v,mulVecLin_apply,sub_mulVec] at he
    exact (add_comm ..).trans (sub_eq_sub_iff_add_eq_add.mp he)) i
  simpa only [T,c.start,cocycle_one ρ u hu,map_one,one_mulVec,zero_add,eq_sub_iff_add_eq] using ht

end
end ZilberPink.Scott
