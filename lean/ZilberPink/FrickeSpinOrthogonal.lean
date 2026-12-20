import ZilberPink.FrickeSpinAction

/-!
# Lifting an orthogonal matrix to a signed quaternion rotation

Successive reflections match the columns while fixing those
already matched. No non-isotropy of the difference is assumed.
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Matrix Coordinates
noncomputable section

def Lift (A : Mat 3) : Prop :=
  ∃ (c : ℂ) (q : H), c^2 = 1 ∧ Quaternion.normSq q = 1 ∧ A = c • spin q

theorem Lift.one : Lift 1 := ⟨1,1,by simp,by simp,by simp [spin_one]⟩

theorem Lift.mul {A B : Mat 3} (ha : Lift A) (hb : Lift B) : Lift (A*B) := by
  obtain ⟨u,q,hu,hq,rfl⟩ := ha
  obtain ⟨v,p,hv,hp,rfl⟩ := hb
  exact ⟨u*v,q*p,by rw [mul_pow,hu,hv,mul_one],by rw [map_mul,hq,hp,mul_one],
    by rw [spin_mul,smul_mul_assoc,mul_smul_comm,smul_smul]⟩

theorem Lift.self {A : Mat 3} (h : Lift A) (v : Vec 3) : A.mulVec v ⬝ᵥ A.mulVec v = v ⬝ᵥ v := by
  obtain ⟨u,q,hu,hq,rfl⟩ := h
  simp only [smul_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← pow_two,hu,one_mul]
  rw [← normSq_pure,pure_spin,map_mul,map_mul,Quaternion.normSq_star,hq,one_mul,mul_one,normSq_pure]

theorem Lift.pair {A : Mat 3} (h : Lift A) (u v : Vec 3) : A.mulVec u ⬝ᵥ A.mulVec v = u ⬝ᵥ v := by
  have he := h.self (u+v)
  simp only [mulVec_add,add_dotProduct,dotProduct_add,h.self,dotProduct_comm v u,
    dotProduct_comm (A.mulVec v) (A.mulVec u)] at he
  linear_combination he/2

private theorem reflect (u : Vec 3) (hu : u ⬝ᵥ u ≠ 0) :
    ∃ A, Lift A ∧ ∀ v, A.mulVec v = v - (2*(u ⬝ᵥ v)/(u ⬝ᵥ u)) • u := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (u ⬝ᵥ u)⁻¹ (by decide : 0 < 2)
  let w := s • u
  have hw : w ⬝ᵥ w = 1 := by
    simp only [w,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← pow_two,hs,inv_mul_cancel₀ hu]
  refine ⟨(-1:ℂ) • spin (pure w),⟨-1,_,by norm_num,by rw [normSq_pure,hw],rfl⟩,fun v => ?_⟩
  rw [smul_mulVec,neg_one_smul,spin_pure,hw,one_smul,neg_sub]
  simp only [w,smul_dotProduct,smul_eq_mul,smul_smul,div_eq_mul_inv,← hs]
  congr 2
  ring

private theorem unit_step (u v : Vec 3) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hn : (u-v) ⬝ᵥ (u-v) ≠ 0) : ∃ A, Lift A ∧ A.mulVec u = v ∧
      ∀ w, u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 → A.mulVec w = w := by
  obtain ⟨A,ha,he⟩ := reflect (u-v) hn
  have hk : 2 * ((u-v) ⬝ᵥ u) = (u-v) ⬝ᵥ (u-v) := by
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm v u,hu,hv]
    ring
  exact ⟨A,ha,by rw [he,hk,div_self hn,one_smul,sub_sub_cancel],
    fun w h₁ h₂ => by simp [he,sub_dotProduct,h₁,h₂]⟩

theorem match_unit (u v : Vec 3) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    ∃ A, Lift A ∧ A.mulVec u = v ∧ ∀ w, u ⬝ᵥ w = 0 → v ⬝ᵥ w = 0 → A.mulVec w = w := by
  by_cases hn : (u-v) ⬝ᵥ (u-v) = 0
  swap
  · exact unit_step u v hu hv hn
  have hv' : (-v) ⬝ᵥ (-v) = 1 := by simp [hv]
  have he : (u- -v) ⬝ᵥ (u- -v) = 4 := by
    simp only [sub_neg_eq_add,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,hu,hv] at hn ⊢
    linear_combination -hn
  obtain ⟨A,ha,he,hh⟩ := unit_step u (-v) hu hv' (he.trans_ne (by norm_num))
  obtain ⟨B,hb,hf,hk⟩ := unit_step (-v) v hv' hv (by
    simp only [sub_dotProduct,dotProduct_sub,neg_dotProduct,dotProduct_neg,hv]
    norm_num)
  refine ⟨B*A,hb.mul ha,by rw [← mulVec_mulVec,he,hf],fun w h₁ h₂ => ?_⟩
  have ht : (-v) ⬝ᵥ w = 0 := by simp [h₂]
  rw [← mulVec_mulVec,hh w h₁ ht,hk w ht h₂]

theorem lift_of_orthogonal {A : Mat 3} (h : A.transpose * A = 1) : Lift A := by
  have aux (S : Finset (Fin 3)) : ∃ B, Lift B ∧ ∀ i ∈ S, B.col i = A.col i := by
    induction S using Finset.induction with
    | empty => exact ⟨1,Lift.one,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨B,hb,he⟩ := ih
      have ha (j k) : A.col j ⬝ᵥ A.col k = (1 : Mat 3) j k := congrArg (fun X : Mat 3 => X j k) h
      have h₁ (j) : B.mulVec ((1 : Mat 3).col j) = B.col j := congrArg (fun X : Mat 3 => X.col j) (mul_one B)
      have h₂ (j k) : B.col j ⬝ᵥ B.col k = (1 : Mat 3) j k := by
        rw [← h₁,← h₁,hb.pair]
        exact congrArg (fun X : Mat 3 => X j k) (show (1 : Mat 3).transpose * 1 = 1 by simp)
      obtain ⟨C,hc,hci,hc'⟩ := match_unit (B.col i) (A.col i) (by simp [h₂]) (by simp [ha])
      refine ⟨C*B,hc.mul hb,fun j hj => ?_⟩
      change C.mulVec (B.col j) = A.col j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hci
      have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact (hc' _ (by simp [h₂,hn]) (by rw [he j hj,ha];simp [hn])).trans (he j hj)
  obtain ⟨B,hb,he⟩ := aux Finset.univ
  have hB : B = A := Matrix.ext fun i j => congrFun (he j (Finset.mem_univ _)) i
  exact hB ▸ hb

end
end ZilberPink.Fuchsian.FrickeSpin
