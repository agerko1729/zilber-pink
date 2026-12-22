import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import ZilberPink.CauchyJetTail
import ZilberPink.CommonPole.Determinant
import ZilberPink.GapDirections

/-! A single sufficiently accurate relation forces a rank drop over the integers. -/

namespace ZilberPink.IncidenceCount

open Matrix
noncomputable section

variable {ν ι : Type} [Fintype ι] {m : ℕ} {X δ : ℝ}

variable [Fintype ν]

theorem dependent_of_one_row (M : ν → ι → ℤ) (a : ν → ℂ) (p : ν) (hX : 1 ≤ X)
    (hM : ∀ i j, ‖(M i j:ℂ)‖ ≤ X) (he : ∀ j, ‖∑ i, a i * (M i j:ℂ)‖ ≤ δ)
    (hs : (Fintype.card ν:ℝ)^Fintype.card ν * X^Fintype.card ν * δ < ‖a p‖) :
    ¬LinearIndependent ℂ (fun i j => (M i j:ℂ)) := by
  classical
  intro hi
  let A : Matrix ν ι ℂ := fun i j => M i j
  have hA : A.rank = Fintype.card ν := hi.rank_matrix
  obtain ⟨r,c,hc⟩ := MinorCorrection.exists_fullRank_minor A
  let D := A.submatrix r c
  let T : Matrix (Fin A.rank) (Fin A.rank) ℤ := fun i j => M (r i) (c j)
  have hd : D.det = (T.det:ℂ) := ((Int.castRingHom ℂ).map_det T).symm
  have hn : T.det ≠ 0 := by
    change D.det ≠ 0 at hc
    rwa [hd,Int.cast_ne_zero] at hc
  have hl : 1 ≤ ‖D.det‖ := by rw [hd,Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn
  have hr : Function.Injective r := by
    intro i j h
    by_contra hij
    exact hc (det_zero_of_row_eq hij (by ext k; simp [h]))
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,by simp [hA]⟩)
  let i := e.symm p
  let u := ∑ k, a (r k) • D k
  have hu (j) : ‖u j‖ ≤ δ := by
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change ‖∑ k, a (e k) * (M (e k) (c j):ℂ)‖ ≤ δ
    rw [e.sum_comp (fun k => a k * (M k (c j):ℂ))]
    exact he _
  have hδ := (norm_nonneg _).trans (hu i)
  have heq : (D.updateRow i u).det = a p * D.det := by
    rw [show u = ∑ k, (a ∘ r) k • D k from rfl,det_updateRow_sum]
    change a (e (e.symm p)) * D.det = _
    rw [e.apply_symm_apply]
  let g k := X * (if k = i then δ else 1)
  have hv := row_bound (D.updateRow i u) g (fun k j => by
    by_cases hk : k = i
    · subst k
      simpa [g] using (hu j).trans (le_mul_of_one_le_left hδ hX)
    simpa [g,hk,D,A] using hM (r k) (c j))
  rw [heq,norm_mul] at hv
  have hg : (∏ k, g k) = X^A.rank*δ := by
    unfold g
    rw [Finset.prod_mul_distrib]
    simp
  rw [hg,←mul_assoc] at hv
  rw [←hA] at hs
  exact hs.not_ge ((le_mul_of_one_le_right (norm_nonneg _) hl).trans hv)

end
end ZilberPink.IncidenceCount

/-!
For a vector of analytic functions, the tail after K terms is
small relative to the largest term on a sufficiently small disk,
provided some coefficient among the first K is bounded below.
-/

namespace ZilberPink.IncidenceCount

open CauchyJet
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {f : ℂ → V} {B a β : ℝ} {K : ℕ}

private theorem tail_unit (hf : DiskBound f 1 B) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (K : ℕ) :
    ‖f z - partialSum f K z‖ ≤ 2*B*‖z‖^K := by
  have hB := hf.nonneg
  have ht : HasSum (fun i : ℕ => z^(i+K) • coefficient f (i+K))
      (f z - partialSum f K z) := (hasSum_nat_add_iff' K).mpr (hf.hasSum (by linarith))
  have hg : HasSum (fun i : ℕ => (B*‖z‖^K)*(1/2:ℝ)^i) (2*B*‖z‖^K) := by
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hasSum_geometric_two.mul_left (B*‖z‖^K)
  refine ht.norm_le_of_bounded hg fun i => (hf.term_le ..).trans ?_
  rw [div_one,pow_add,mul_comm (‖z‖^i),←mul_assoc]
  gcongr

theorem uniform_coefficient (B b : ℝ) (hb : 0 < b) :
    ∃ K : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ f : ℂ → V, DiskBound f 1 B →
      (∃ z, ‖z‖ ≤ 1/2 ∧ b ≤ ‖f z‖) → ∃ i : Fin K, a ≤ ‖coefficient f i‖ := by
  open Filter in
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul (2*B)
  rw [mul_zero] at ht
  obtain ⟨K,hK⟩ := (ht.eventually (gt_mem_nhds (half_pos hb))).exists
  let a := b/(2*((K:ℝ)+1))
  have ha : 0 < a := by unfold a;positivity
  refine ⟨K,a,ha,?_⟩
  rintro f hf ⟨z,hz,hfz⟩
  by_contra! h
  have hp : ‖partialSum f K z‖ ≤ (K:ℝ)*a := by
    unfold partialSum
    rw [←Fin.sum_univ_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin K, a := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))).trans (h i).le
      _ = _ := by simp
  have he : ((K:ℝ)+1)*a = b/2 := by unfold a;field_simp
  linarith [hf.tail hz K,norm_sub_norm_le (f z) (partialSum f K z)]

omit [CompleteSpace V] in
def magnitude (f : ℂ → V) (i : Fin K) (d : ℝ) := ‖coefficient f i‖ * d^i.val

/-- A single Taylor order dominates all other terms. -/
def Dominant (f : ℂ → V) (β d : ℝ) (i : Fin K) : Prop :=
  (∀ j : Fin K, magnitude f j d ≤ magnitude f i d) ∧
  ∀ j : Fin K, j ≠ i → magnitude f j d ≤ β * magnitude f i d

theorem dominant_error (hf : DiskBound f 1 B) (ha : 0 < a) (hK : ∃ j : Fin K, a ≤ ‖coefficient f j‖)
    {i : Fin K} {z : ℂ} (hz : 0 < ‖z‖) (hu : ‖z‖ ≤ β) (hb : β ≤ 1/2)
    (hd : Dominant f β ‖z‖ i) :
    0 < ‖coefficient f i‖ ∧
      ‖f z - z^i.val • coefficient f i‖ ≤ (K+2*B/a)*β*magnitude f i ‖z‖ := by
  obtain ⟨j,hj⟩ := hK
  have hB := hf.nonneg
  have hβ := hz.trans_le hu
  let u := magnitude f i ‖z‖
  have hh : a*‖z‖^j.val ≤ u :=
    (mul_le_mul_of_nonneg_right hj (by positivity)).trans (hd.1 j)
  have hu' : 0 < u := (by positivity : 0 < a*‖z‖^j.val).trans_le hh
  refine ⟨pos_of_mul_pos_left hu' (by positivity),?_⟩
  have he : ‖f z - partialSum f K z‖ ≤ (2*B/a)*β*u := by
    refine (tail_unit hf (hu.trans hb) K).trans ?_
    calc
      _ ≤ 2*B * ‖z‖^(j.val+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hz.le (by linarith) j.isLt) (by positivity)
      _ = (2*B/a)*‖z‖*(a*‖z‖^j.val) := by rw [pow_succ];field_simp
      _ ≤ _ := by gcongr
  let S := Finset.univ.erase i
  let g (j : Fin K) := z^j.val • coefficient f j
  have hg : partialSum f K z = ∑ j, g j := (Fin.sum_univ_eq_sum_range _ _).symm
  have ht : ‖partialSum f K z - g i‖ ≤ (K:ℝ)*β*u := by
    rw [hg,←Finset.sum_erase_add _ _ (Finset.mem_univ i),add_sub_cancel_right]
    refine (norm_sum_le S g).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, β*u := Finset.sum_le_sum fun j hj => by
        rw [show ‖g j‖ = magnitude f j ‖z‖ by simp [g,magnitude,norm_smul,mul_comm]]
        exact hd.2 j (Finset.ne_of_mem_erase hj)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
        gcongr
        simpa using Finset.card_le_univ S
  rw [show f z - z^i.val • coefficient f i = (f z - partialSum f K z) + (partialSum f K z - g i) by simp [g]]
  exact (norm_add_le ..).trans ((add_le_add he ht).trans_eq (by unfold u;ring))

end
end ZilberPink.IncidenceCount

/-!
At small radii either one order dominates or two orders are
comparable. For a fixed comparable pair, the allowed radii lie
in one interval of bounded logarithmic length.
-/

namespace ZilberPink.IncidenceCount

open CauchyJet
noncomputable section

open Real
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {f : ℂ → V} {K : ℕ} {β d t R : ℝ}

/-- Different orders, both within the tolerance of the largest Taylor term. -/
def ComparableOrders (f : ℂ → V) (β d : ℝ) (i j : Fin K) : Prop :=
  i < j ∧ 0 < magnitude f i d ∧ β*magnitude f i d ≤ magnitude f j d ∧
    β*magnitude f j d ≤ magnitude f i d

theorem jet_cases (hc : ∃ i : Fin K, 0 < ‖coefficient f i‖) (hd : 0 < d)
    (hb : 0 < β) (hu : β ≤ 1) :
    (∃ i : Fin K, Dominant f β d i) ∨ (∃ i j : Fin K, ComparableOrders f β d i j) := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i : Fin K => magnitude f i d) ⟨k,Finset.mem_univ _⟩
  have hi' := fun j => hi j (Finset.mem_univ j)
  have hp : 0 < magnitude f i d := (mul_pos hk (pow_pos hd k.val)).trans_le (hi' k)
  by_cases he : ∀ j : Fin K, j ≠ i → magnitude f j d ≤ β*magnitude f i d
  · exact Or.inl ⟨i,hi',he⟩
  push Not at he
  obtain ⟨j,hj,hj'⟩ := he
  have hq := (mul_pos hb hp).trans hj'
  have hv := (mul_le_of_le_one_left hq.le hu).trans (hi' j)
  right
  rcases lt_or_gt_of_ne hj with h|h
  · exact ⟨j,i,h,hq,hv,hj'.le⟩
  exact ⟨i,j,h,hp,hj'.le,hv⟩

theorem ComparableOrders.ratio {i j : Fin K}
    (h : ComparableOrders f β d i j) (h' : ComparableOrders f β t i j)
    (hd : 0 < d) (ht : 0 < t) (hβ : 0 < β) (hr : 0 ≤ R) (hb : -R ≤ 2*log β) :
    exp (-R)*d ≤ t := by
  have hq := (mul_pos hβ h.2.1).trans_le h.2.2.1
  have hi := (pos_of_mul_pos_left h.2.1 (pow_pos hd _).le).ne'
  have hj := (pos_of_mul_pos_left hq (pow_pos hd _).le).ne'
  have h₁ := log_le_log (mul_pos hβ hq) h.2.2.2
  have h₂ := log_le_log (mul_pos hβ h'.2.1) h'.2.2.1
  rw [log_mul hβ.ne' hq.ne'] at h₁
  rw [log_mul hβ.ne' h'.2.1.ne'] at h₂
  simp only [magnitude,log_mul hi (pow_ne_zero _ hd.ne'),log_mul hj (pow_ne_zero _ hd.ne'),
    log_mul hi (pow_ne_zero _ ht.ne'),log_mul hj (pow_ne_zero _ ht.ne'),log_pow] at h₁ h₂
  have hgap : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h.1
  rw [←exp_log hd,←exp_log ht,←exp_add,exp_le_exp]
  by_cases he : log t ≤ log d
  · nlinarith only [hb,h₁,h₂,mul_nonneg (sub_nonneg.mpr hgap) (sub_nonneg.mpr he)]
  linarith

end
end ZilberPink.IncidenceCount

/-!
If the same Taylor term dominates at each sample, its coefficient
vector gives a common approximate relation. Integer minors then
force exact dependence.
-/

namespace ZilberPink.IncidenceCount

open CauchyJet
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]
variable {f : ℂ → U → ℂ} {B a β X : ℝ} {K : ℕ}

theorem dominant_dependent (hf : DiskBound f 1 B) (ha : 0 < a) (hK : ∃ j : Fin K, a ≤ ‖coefficient f j‖)
    (Y : U → I → ℤ) (z : I → ℂ) (m : Fin K) (hI : Nonempty I)
    (hX : 1 ≤ X) (hb : β ≤ 1/2) (hy : ∀ j i, ‖(Y j i:ℂ)‖ ≤ X)
    (hz : ∀ i, 0 < ‖z i‖ ∧ ‖z i‖ ≤ β ∧ Dominant f β ‖z i‖ m)
    (he : ∀ i, ∑ j, f (z i) j*(Y j i:ℂ) = 0)
    (hs : (Fintype.card U:ℝ)^(Fintype.card U+1) * X^(Fintype.card U+1) * ((K+2*B/a)*β) < 1) :
    ¬LinearIndependent ℂ (fun j i => (Y j i:ℂ)) := by
  classical
  let b := coefficient f m
  let d := (K+2*B/a)*β
  let u := Fintype.card U
  have h (i) := dominant_error hf ha hK (hz i).1 (hz i).2.1 hb (hz i).2.2
  obtain ⟨i⟩ := hI
  have hp : 0 < ‖b‖ := (h i).1
  have hn : 0 ≤ d := by
    have := hf.nonneg
    have := ((hz i).1.trans_le (hz i).2.1).le
    unfold d;positivity
  obtain ⟨p,hp'⟩ : ∃ p, ‖b‖ ≤ ‖b p‖ := by
    by_contra! hh
    exact lt_irrefl _ ((pi_norm_lt_iff hp).mpr hh)
  apply dependent_of_one_row Y b p hX hy (δ:=u*d*‖b‖*X)
  · intro i
    apply le_of_mul_le_mul_left _ (pow_pos (hz i).1 m.val)
    let w := z i
    have hrel : w^m.val * (∑ j, b j*(Y j i:ℂ)) =
        ∑ j, (w^m.val • b - f w) j * (Y j i:ℂ) := by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_assoc,Finset.mul_sum,Finset.sum_sub_distrib]
      rw [he i,sub_zero]
    calc
      _ = ‖w^m.val * (∑ j, b j*(Y j i:ℂ))‖ := by rw [norm_mul,norm_pow]
      _ ≤ ∑ _ : U, (d*(‖b‖*‖w‖^m.val))*X := by
        rw [hrel]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        refine mul_le_mul ?_ (hy ..) (norm_nonneg _) (by positivity)
        refine (norm_le_pi_norm _ _).trans ?_
        rw [norm_sub_rev]
        exact (h i).2
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,u,w];ring
  calc
    _ = ((u:ℝ)^(u+1)*X^(u+1)*d)*‖b‖ := by unfold u;ring
    _ < 1*‖b‖ := mul_lt_mul_of_pos_right hs hp
    _ ≤ _ := by simpa using hp'

end
end ZilberPink.IncidenceCount
