import Mathlib.LinearAlgebra.Matrix.Rank
import ZilberPink.CauchyJetTail
import ZilberPink.GapDirections

/-!
# Integer matrices close to matrices of smaller rank

Expand a square minor by multilinearity. If the approximation has
at most half the required rank, each surviving determinant uses
errors in at least half its rows.
-/

namespace ZilberPink.IncidenceCount

open Matrix
noncomputable section

variable {ν ι : Type} [Fintype ι] {m t : ℕ} {X δ : ℝ}

theorem row_bound (D : Matrix (Fin m) (Fin m) ℂ) (g : Fin m → ℝ)
    (hg : ∀ i j, ‖D i j‖ ≤ g i) : ‖D.det‖ ≤ (m:ℝ)^m * ∏ i, g i := by
  have h : 0 ≤ ∏ i, g i := Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hg i i)
  rw [←det_transpose,det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin m), ∏ i, g i := by
      apply Finset.sum_le_sum
      intro σ _
      have hk : ‖∏ i, D i (σ i)‖ ≤ ∏ i, g i := by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hg i (σ i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simpa [he] using hk
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast m.factorial_le_pow) h

private theorem kept_rows (U : ν → ι → ℂ) (r : Fin m → ν) (c : Fin m → ι)
    (D : Matrix (Fin m) (Fin m) ℂ) (hd : D.det ≠ 0) (s : Finset (Fin m))
    (he : ∀ i ∈ s, ∀ j, D i j = U (r i) (c j)) :
    s.card ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range U)) := by
  let V := fun i : s => U (r i)
  have hi : LinearIndependent ℂ V := by
    let p : (ι → ℂ) →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun j => LinearMap.proj (c j)
    apply LinearIndependent.of_comp p
    have hh := (linearIndependent_rows_of_det_ne_zero hd).comp (fun i : s => i.val) Subtype.val_injective
    convert hh using 1
    ext i j
    exact (he i i.property j).symm
  have h : Set.range V ⊆ Set.range U := by rintro _ ⟨i,rfl⟩; exact ⟨r i,rfl⟩
  simpa only [finrank_span_eq_card hi,Fintype.card_coe] using Submodule.finrank_mono (Submodule.span_mono (R:=ℂ) h)

private theorem small_minor (U : ν → ι → ℂ) (r : Fin m → ν) (c : Fin m → ι)
    (D : Matrix (Fin m) (Fin m) ℂ) (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hD : ∀ i j, ‖D i j‖ ≤ X) (he : ∀ i j, ‖D i j - U (r i) (c j)‖ ≤ δ)
    (hu : 2*Module.finrank ℂ (Submodule.span ℂ (Set.range U)) ≤ m) :
    ‖D.det‖ ≤ (2*m*(X+1)*Real.sqrt δ)^m := by
  classical
  let P : Matrix (Fin m) (Fin m) ℂ := fun i j => U (r i) (c j)
  let F (s : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℂ := s.piecewise P (D-P)
  have hF : D.det = ∑ s, (F s).det := by
    have h := Matrix.detRowAlternating.map_add_univ P (D-P)
    change (P + (D-P)).det = ∑ s, (F s).det at h
    simpa using h
  have hb (s : Finset (Fin m)) : ‖(F s).det‖ ≤ ((m:ℝ)*(X+1)*Real.sqrt δ)^m := by
    by_cases hn : (F s).det = 0
    · rw [hn,norm_zero]; positivity
    have hk := kept_rows U r c (F s) hn s (fun i hi j => by simp [F,hi,P])
    have hc : m ≤ 2*sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    have hg (i j) : ‖F s i j‖ ≤ (X+1)*(if i ∈ sᶜ then δ else 1) := by
      by_cases hi : i ∈ s
      · simp only [F,Finset.piecewise,Finset.mem_compl,hi,not_true_eq_false,if_false,if_true,mul_one,P]
        linarith only [norm_sub_norm_le (U (r i) (c j)) (D i j),
          norm_sub_rev (U (r i) (c j)) (D i j),he i j,hD i j,hδ']
      simp only [F,Finset.piecewise,Finset.mem_compl,hi,not_false_eq_true,if_false,if_true]
      exact (he i j).trans (le_mul_of_one_le_left hδ (by linarith))
    refine (row_bound (F s) _ hg).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_ite_mem_eq,Finset.prod_const,Finset.prod_const,Finset.card_fin,
      mul_pow,mul_pow,mul_assoc]
    gcongr
    calc
      _ = Real.sqrt δ^(2*sᶜ.card) := by rw [pow_mul,Real.sq_sqrt hδ]
      _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hδ') hc
  rw [hF]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hb s).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,←mul_pow,mul_assoc]

variable [Fintype ν]

/-- A low-rank approximation bounds the number of independent integer rows.
The exponent on the entry bound does not grow with the matrix size. -/
theorem dependent_of_approx (M : ν → ι → ℤ) (U : ν → ι → ℂ)
    (hm : 0 < Fintype.card ν) (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hM : ∀ i j, ‖(M i j:ℂ)‖ ≤ X) (he : ∀ i j, ‖(M i j:ℂ)-U i j‖ ≤ δ)
    (hu : Module.finrank ℂ (Submodule.span ℂ (Set.range U)) ≤ t) (ht : 2*t ≤ Fintype.card ν)
    (hs : (4*((Fintype.card ν:ℝ)+1)*(X+1))^2*δ < 1) :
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
  have hv := small_minor U r c D hX hδ hδ' (fun i j => hM (r i) (c j)) (fun i j => he (r i) (c j))
    ((Nat.mul_le_mul_left 2 hu).trans (ht.trans_eq hA.symm))
  have hq : (2*(A.rank:ℝ)*(X+1)*Real.sqrt δ)^2 < 1 := by
    rw [mul_pow,Real.sq_sqrt hδ,hA]
    refine lt_of_le_of_lt ?_ hs
    gcongr <;> linarith
  exact hl.not_gt (hv.trans_lt (pow_lt_one₀ (by positivity) (by nlinarith only [hq]) (by omega)))

end
end ZilberPink.IncidenceCount

/-!
# Analytic elimination and approximation of columns

Eliminate one column at a time, bounding the resulting analytic
coefficients on a fixed disk. Taking n Taylor terms in each
coefficient uses at most n columns per surviving index.
-/

namespace ZilberPink.IncidenceCount

open Metric CauchyJet
noncomputable section

variable {I J : Type*} [Fintype J] [DecidableEq J]

def Controlled (g : ℂ → ℂ) (w : ℂ) (r C : ℝ) : Prop :=
  ∀ t ∈ closedBall w r, AnalyticAt ℂ g t ∧ ‖g t‖ ≤ C

def Reduces (z : I → ℂ) (V : J → I → ℂ) (w : ℂ) (r C : ℝ) (T : ℕ) : Prop :=
  ∀ s : Finset J, T < s.card → ∃ j ∈ s, ∃ g : J → ℂ → ℂ,
    (∀ l ∈ s.erase j, Controlled (g l) w r C) ∧
    ∀ i, V j i = ∑ l ∈ s.erase j, g l (z i)*V l i

variable {z : I → ℂ} {V : J → I → ℂ} {w : ℂ} {r C : ℝ} {T : ℕ}

/-- A crude bound depending only on the original number of columns. -/
def eliminationBound (q : ℕ) (C : ℝ) := (1 + q*C)^q

omit [DecidableEq J] in
private theorem sum_bound {s : Finset J} {f : J → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ j ∈ s, ‖f j‖ ≤ B) :
    ‖∑ j ∈ s, f j‖ ≤ Fintype.card J * B := by
  calc
    _ ≤ ∑ j ∈ s, B := (norm_sum_le _ _).trans (Finset.sum_le_sum h)
    _ = (s.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) hB

theorem Reduces.eliminate (h : Reduces z V w r C T) (hC : 1 ≤ C) :
    ∃ s : Finset J, s.card ≤ T ∧ ∃ g : J → J → ℂ → ℂ,
      (∀ j l, Controlled (g j l) w r (eliminationBound (Fintype.card J) C)) ∧
      ∀ j i, V j i = ∑ l ∈ s, g j l (z i)*V l i := by
  let B := 1 + (Fintype.card J:ℝ)*C
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have he (u : Finset J) : ∃ s : Finset J, s.card ≤ T ∧ ∃ g : J → J → ℂ → ℂ,
      (∀ j l, Controlled (g j l) w r (B^u.card)) ∧
      ∀ j ∈ u, ∀ i, V j i = ∑ l ∈ s, g j l (z i)*V l i := by
    induction u using Finset.strongInduction with
    | H u ih =>
      by_cases hu : u.card ≤ T
      · refine ⟨u,hu,fun j l _ => if j = l then 1 else 0,?_,?_⟩
        · intro j l t _
          refine ⟨analyticAt_const,le_trans ?_ (one_le_pow₀ hB)⟩
          by_cases hl : j = l <;> simp [hl]
        intro j hj i
        simp [ite_mul,hj]
      obtain ⟨j,hj,f,hf,hr⟩ := h u (by omega)
      let v := u.erase j
      obtain ⟨s,hs,g,hg,he⟩ := ih v (Finset.erase_ssubset hj)
      have hv : v.card+1 = u.card := Finset.card_erase_add_one hj
      let G := fun a l t => if a = j then ∑ b ∈ v, f b t * g b l t else g a l t
      refine ⟨s,hs,G,?_,?_⟩
      · intro a l t ht
        by_cases ha : a = j
        · have hh : G a l = fun t => ∑ b ∈ v, f b t*g b l t := by ext;simp [G,ha]
          rw [hh]
          refine ⟨Finset.analyticAt_fun_sum _ (fun b hb => ((hf b hb t ht).1).mul (hg b l t ht).1),?_⟩
          refine (sum_bound (s:=v) (B:=C*B^v.card) (by positivity) ?_).trans ?_
          · intro b hb
            rw [norm_mul]
            exact mul_le_mul (hf b hb t ht).2 (hg b l t ht).2 (norm_nonneg _) (by linarith)
          rw [←hv,pow_succ',←mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
        have hh : G a l = g a l := by ext;simp [G,ha]
        rw [hh]
        exact ⟨(hg a l t ht).1,(hg a l t ht).2.trans (pow_le_pow_right₀ hB (by omega))⟩
      intro a ha i
      by_cases hn : a = j
      · subst a
        rw [hr]
        simp only [G,if_true,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b hb
        rw [he b hb i,Finset.mul_sum]
      simpa only [G,if_neg hn] using he a (Finset.mem_erase.mpr ⟨hn,ha⟩) i
  obtain ⟨s,hs,g,hg,he⟩ := he Finset.univ
  exact ⟨s,hs,g,hg,fun j => he j (Finset.mem_univ j)⟩

private theorem Controlled.tail {g : ℂ → ℂ} (h : Controlled g w r C) (hr : 0 < r)
    {H : ℝ} (hH : 2 ≤ H) {t : ℂ} (ht : dist t w ≤ r/H) (n : ℕ) :
    ‖g t - partialSum (fun s => g (w+s)) n (t-w)‖ ≤ 2*C*(H⁻¹)^n := by
  let f := fun s => g (w+s)
  have hh (s : ℂ) (hs : ‖s‖ ≤ r) : w+s ∈ closedBall w r := by simpa [dist_eq_norm] using hs
  have hf : DiskBound f r C := ⟨hr,fun s hs => (h _ (hh s hs)).1.comp_of_eq
    (analyticAt_const.add analyticAt_id) rfl,fun s hs => (h _ (hh s hs)).2⟩
  have h₀ := hf.nonneg
  have ht' : ‖t-w‖/r ≤ H⁻¹ := by
    rw [div_le_iff₀ hr,mul_comm,←div_eq_mul_inv,←dist_eq_norm]
    exact ht
  have hp : 0 < H := by linarith
  have hu : H⁻¹ ≤ (1/2:ℝ) := by rw [one_div];exact inv_anti₀ (by norm_num) hH
  have hz : ‖t-w‖ < r := (div_lt_one hr).mp ((ht'.trans hu).trans_lt (by norm_num))
  have hsum : HasSum (fun i : ℕ => (t-w)^(i+n) • coefficient f (i+n))
      (f (t-w)-partialSum f n (t-w)) := (hasSum_nat_add_iff' n).mpr (hf.hasSum hz)
  have hg : HasSum (fun i : ℕ => (C*(H⁻¹)^n)*(1/2:ℝ)^i) (2*C*(H⁻¹)^n) := by
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hasSum_geometric_two.mul_left (C*(H⁻¹)^n)
  rw [show f (t-w) = g t by simp [f]] at hsum
  refine hsum.norm_le_of_bounded hg fun i => (hf.term_le _ _).trans ?_
  rw [Nat.add_comm i n,pow_add,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht' n) h₀)
    (pow_le_pow_left₀ (by positivity) (ht'.trans hu) i) (by positivity) (by positivity)


/-- Truncating the analytic coefficients on a smaller disk gives a
rank bound for the resulting matrix, uniformly in the number of rows. -/
theorem Reduces.approximate (h : Reduces z V w r C T) (hC : 1 ≤ C) (hr : 0 < r)
    {X H : ℝ} (hH : 2 ≤ H) (hz : ∀ i, dist (z i) w ≤ r/H) (hv : ∀ j i, ‖V j i‖ ≤ X)
    (n : ℕ) : ∃ U : Matrix I J ℂ, U.rank ≤ T*n ∧ ∀ j i,
      ‖V j i - U i j‖ ≤ 2*Fintype.card J*eliminationBound (Fintype.card J) C*X*(H⁻¹)^n := by
  obtain ⟨s,hs,g,hg,he⟩ := h.eliminate hC
  let A : Matrix I (s × Fin n) ℂ := fun i l => (z i - w)^l.2.val * V l.1.val i
  let B : Matrix (s × Fin n) J ℂ := fun l j => coefficient (fun t => g j l.1.val (w+t)) l.2.val
  refine ⟨A*B,(Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans ?_),?_⟩
  · simpa using Nat.mul_le_mul_right n hs
  intro j i
  have e : (A*B) i j = ∑ l ∈ s, partialSum (fun t => g j l (w+t)) n (z i-w)*V l i := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type,←Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro l _
    rw [partialSum,Finset.sum_mul,←Fin.sum_univ_eq_sum_range]
    simp only [A,B,smul_eq_mul,mul_right_comm]
  let D := 2*eliminationBound (Fintype.card J) C*(H⁻¹)^n
  have hd : 0 ≤ D := by unfold D eliminationBound;positivity
  have hx := (norm_nonneg _).trans (hv j i)
  rw [he j i,e,← Finset.sum_sub_distrib]
  refine (sum_bound (B:=D*X) (by positivity) ?_).trans_eq ?_
  · intro l _
    rw [←sub_mul,norm_mul]
    exact mul_le_mul ((hg j l).tail hr hH (hz i) n) (hv l i) (norm_nonneg _) hd
  unfold D
  ring

end
end ZilberPink.IncidenceCount
