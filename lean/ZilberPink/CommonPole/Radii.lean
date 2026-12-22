import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import ZilberPink.CMGaloisRoot
import ZilberPink.Elliptic.Resultant

/-!
# Covering samples away from a finite set

Group the samples by nearest puncture and logarithmic distance.
Each annulus fits inside a square cut into $O(H^2)$ smaller boxes.
-/

namespace ZilberPink.IncidenceCount

open Real
noncomputable section

private def radius (n : ℕ) := exp (-(n:ℝ))

private theorem annulus {d R : ℝ} (hd : exp (-R) ≤ d) (hu : d ≤ 1) :
    let n := ⌊-log d⌋₊
    n ≤ ⌊R⌋₊ ∧ d ≤ radius n ∧ radius n ≤ 3*d := by
  have h₀ := (exp_pos _).trans_le hd
  have h₁ := log_le_log (exp_pos _) hd
  rw [log_exp] at h₁
  refine ⟨Nat.floor_le_floor (by linarith),?_,?_⟩
  · have h := Nat.floor_le (neg_nonneg.mpr (log_nonpos h₀.le hu))
    exact (exp_log h₀).ge.trans (exp_le_exp.mpr (by linarith))
  have h := Nat.lt_floor_add_one (-log d)
  calc
    _ ≤ exp (1+log d) := exp_le_exp.mpr (by linarith)
    _ ≤ 3*d := by rw [exp_add,exp_log h₀]; exact mul_le_mul_of_nonneg_right exp_one_lt_three.le h₀.le

private def bin (a H t : ℝ) := ⌊(t+a)/(a/(24*H))⌋₊

private theorem bin_bound {a H t : ℝ} (ha : 0 < a) (hH : 0 < H) (ht : |t| ≤ a) :
    bin a H t ≤ ⌊48*H⌋₊ := by
  apply Nat.floor_le_floor
  have h := (le_abs_self t).trans ht
  rw [div_le_iff₀ (by positivity : 0 < a/(24*H)),show 48*H*(a/(24*H)) = 2*a by field_simp; ring]
  linarith

private theorem bin_distance {a H u v : ℝ} (ha : 0 < a) (hH : 0 < H)
    (hu : |u| ≤ a) (hv : |v| ≤ a) (he : bin a H u = bin a H v) :
    |u-v| ≤ a/(24*H) := by
  let w := a/(24*H)
  have hw : 0 < w := by unfold w; positivity
  have h (t : ℝ) (ht : |t| ≤ a) : (bin a H t:ℝ)*w ≤ t+a ∧ t+a ≤ ((bin a H t:ℝ)+1)*w := by
    have h₀ : 0 ≤ (t+a)/w := div_nonneg (by linarith [(abs_le.mp ht).1]) hw.le
    exact ⟨(le_div_iff₀ hw).mp (Nat.floor_le h₀),(div_le_iff₀ hw).mp (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hu₁,hu₂⟩ := h u hu
  obtain ⟨hv₁,hv₂⟩ := h v hv
  rw [he] at hu₁ hu₂
  change |u-v| ≤ w
  rw [abs_le]
  constructor <;> linarith

/-- Select a small cluster with room for an analytic disk about a
sample in the cluster. Repetitions of the same coordinate are allowed. -/
theorem annulus_cluster {ι : Type*} (S : Finset ℂ) (E : Finset ι) (z : ι → ℂ)
    {R H : ℝ} (hS : 0 ∈ S) (hE : E.Nonempty) (hR : 1 ≤ R) (hH : 2 ≤ H)
    (hz : ∀ i ∈ E, ‖z i‖ ≤ 1) (hd : ∀ i ∈ E, ∀ s ∈ S, exp (-R) ≤ ‖z i-s‖) :
    ∃ F ⊆ E, ∃ i ∈ F, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ s ∈ S, 4*r ≤ ‖z i-s‖) ∧ (∀ j ∈ F, ‖z j-z i‖ ≤ r/H) ∧
      (E.card:ℝ) ≤ 2401*S.card*(1+R)*H^2*F.card := by
  classical
  have hH' : 0 < H := by linarith
  choose s hs hmin using fun i => Finset.exists_min_image S (fun u => ‖z i-u‖) ⟨0,hS⟩
  let v i := z i-s i
  let n i := ⌊-log ‖v i‖⌋₊
  let a i := radius (n i)
  have ha (i) : 0 < a i := exp_pos _
  have hscale (i) (hi : i ∈ E) : n i ≤ ⌊R⌋₊ ∧ ‖v i‖ ≤ a i ∧ a i ≤ 3*‖v i‖ := by
    apply annulus (hd i hi _ (hs i))
    exact (hmin i 0 hS).trans (by simpa using hz i hi)
  have hre (i) (hi : i ∈ E) := (Complex.abs_re_le_norm (v i)).trans (hscale i hi).2.1
  have him (i) (hi : i ∈ E) := (Complex.abs_im_le_norm (v i)).trans (hscale i hi).2.1
  let b i := (s i, n i, bin (a i) H (v i).re, bin (a i) H (v i).im)
  let U := Finset.range (⌊48*H⌋₊+1)
  let T := S ×ˢ (Finset.range (⌊R⌋₊+1) ×ˢ (U ×ˢ U))
  have hb (i) (hi : i ∈ E) : b i ∈ T := by
    simp only [b,T,U,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨hs i,(hscale i hi).1,bin_bound (ha i) hH' (hre i hi),bin_bound (ha i) hH' (him i hi)⟩
  have hT : T.Nonempty := by obtain ⟨i,hi⟩ := hE; exact ⟨b i,hb i hi⟩
  have ht : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  have he : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
  obtain ⟨c,_,hc⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hb hT
    (show T.card • ((E.card:ℝ)/T.card) ≤ E.card by rw [nsmul_eq_mul,mul_div_cancel₀ _ ht.ne'])
  let F := E.filter (fun i => b i = c)
  have hF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (div_pos he ht).trans_le hc)
  obtain ⟨i,hi⟩ := hF
  obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
  refine ⟨F,Finset.filter_subset _ _,i,hi,a i/12,div_pos (ha i) (by norm_num),?_,?_,?_,?_⟩
  · have h : a i ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
    linarith
  · intro u hu
    exact (show 4*(a i/12) ≤ ‖v i‖ by linarith [(hscale i hi').2.2]).trans (hmin i u hu)
  · intro j hj
    obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj
    have h := hj''.trans hi''.symm
    simp only [b,Prod.mk.injEq] at h
    have hji : a j = a i := congrArg radius h.2.1
    rw [hji] at h
    have h₁ := bin_distance (ha i) hH' ((hre j hj').trans_eq hji) (hre i hi') h.2.2.1
    have h₂ := bin_distance (ha i) hH' ((him j hj').trans_eq hji) (him i hi') h.2.2.2
    rw [show z j-z i = v j-v i by unfold v; rw [h.1]; ring]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have h₁ : (⌊R⌋₊:ℝ)+1 ≤ 1+R := by linarith [Nat.floor_le (by linarith : 0 ≤ R)]
  have h₂ : (⌊48*H⌋₊:ℝ)+1 ≤ 49*H := by linarith [Nat.floor_le (by positivity : 0 ≤ 48*H)]
  have hcard : (T.card:ℝ) ≤ 2401*S.card*(1+R)*H^2 := by
    simp only [T,U,Finset.card_product,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [show 2401*(S.card:ℝ)*(1+R)*H^2 = S.card*((1+R)*(49*H*(49*H))) by ring]
    gcongr
  exact ((div_le_iff₀ ht).mp hc).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _))

end
end ZilberPink.IncidenceCount

/-!
# How many conjugates fit in a small disk?

The product of the ordered differences of distinct roots has
absolute value at least one. Each factor is at most twice the
house bound, while pairs in the cluster admit the smaller bound.
-/

namespace ZilberPink.IncidenceCount

open Polynomial Real Precision.LineApprox RootCluster
noncomputable section

/-- Count distinct conjugates. A disk of radius `exp (-R)` suffices. -/
theorem cluster_bound {x : ℂ} {B R : ℝ} (hx : IsIntegral ℤ x) (hB : 2 ≤ B)
    (hh : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ B) (S : Finset ℂ)
    (hs : ∀ y ∈ S, ∃ σ : ℂ ≃+* ℂ, σ x = y)
    (hc : ∀ y ∈ S, ∀ z ∈ S, ‖y-z‖ ≤ 2*exp (-R)) :
    (S.card:ℝ)*((S.card:ℝ)-1)*R ≤ ((minpoly ℚ x).natDegree:ℝ)^2*(1+log B) := by
  classical
  let p := minpoly ℤ x
  let E := entries (poly p)
  have hp : p.Monic := minpoly.monic hx
  have hm : (poly p).Monic := hp.map _
  have hd : E.card = (minpoly ℚ x).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,hp.natDegree_map]
    exact (card_entries _).trans (degree_poly _)
  have he (y : ℂ) : y ∈ (poly p).roots ↔ ∃ σ : ℂ ≃+* ℂ, σ x = y := by
    rw [mem_roots hm.ne_zero,IsRoot,eval_map]
    change aeval y p = 0 ↔ _
    constructor
    · exact fun h => Legendre.CM.automorphism_of_integral_root hx ⟨p,hp,h⟩ h
    rintro ⟨σ,rfl⟩
    exact (aeval_algHom_apply σ.toRingHom.toIntAlgHom x p).trans (by rw [minpoly.aeval,map_zero])
  have hnorm (i : ℂ × ℕ) (hi : i ∈ E) : ‖i.1‖ ≤ B := by
    obtain ⟨σ,hσ⟩ := (he i.1).mp (Multiset.mem_of_mem_toEnumFinset hi)
    rw [←hσ]; exact hh σ
  let T := E ×ˢ E
  let d := fun w : (ℂ × ℕ) × (ℂ × ℕ) => sep w.1.1 w.2.1
  have hprod : 1 ≤ ∏ w ∈ T, d w := by
    have h := difference_bound hp.ne_zero
    rw [hm.leadingCoeff,norm_one,one_pow,one_mul] at h
    rw [show T = E ×ˢ E from rfl,Finset.prod_product]
    exact h
  have hsum := log_nonneg hprod
  rw [log_prod (fun w _ => (sep_pos w.1.1 w.2.1).ne')] at hsum
  let saving := fun w => 1+log B-log (d w)
  have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hpos (w) (hw : w ∈ T) : 0 ≤ saving w := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hw
    have hu : d w ≤ 2*B := by
      unfold d sep
      split_ifs
      · linarith
      linarith [norm_sub_le w.1.1 w.2.1,hnorm _ hi,hnorm _ hj]
    have ht := log_le_log (sep_pos _ _) hu
    rw [log_mul (by norm_num) (by linarith)] at ht
    unfold saving d
    linarith
  let F := fun w : ℂ × ℂ => ((w.1,(0:ℕ)),(w.2,(0:ℕ)))
  let U := S.offDiag.image F
  have hu : U ⊆ T := by
    have h (y : ℂ) (hy : y ∈ S) : (y,0) ∈ E :=
      (Multiset.mem_toEnumFinset _ _).mpr (Multiset.count_pos.mpr ((he y).mpr (hs y hy)))
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h₁,h₂,_⟩ := Finset.mem_offDiag.mp hv
    exact Finset.mem_product.mpr ⟨h _ h₁,h _ h₂⟩
  have hcard : (U.card:ℝ) = (S.card:ℝ)*((S.card:ℝ)-1) := by
    have hF : Function.Injective F := fun _ _ h => congrArg (fun w => (w.1.1,w.2.1)) h
    rw [show U = S.offDiag.image F from rfl,Finset.card_image_of_injective _ hF,Finset.offDiag_card,
      Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
    ring
  calc
    _ = ∑ _ ∈ U, R := by rw [Finset.sum_const,nsmul_eq_mul,hcard]
    _ ≤ ∑ w ∈ U, saving w := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp hv
      have ht := log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hc _ h₁ _ h₂)
      rw [log_mul (by norm_num) (exp_ne_zero _),log_exp] at ht
      simp only [saving,d,F,sep,if_neg hne]
      linarith [log_nonneg (by linarith : 1 ≤ B)]
    _ ≤ ∑ w ∈ T, saving w := Finset.sum_le_sum_of_subset_of_nonneg hu (fun w hw _ => hpos w hw)
    _ ≤ _ := by
      rw [show ∑ w ∈ T, saving w = (T.card:ℝ)*(1+log B) - ∑ w ∈ T, log (d w) by
        simp only [saving,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]]
      rw [show T.card = E.card*E.card from Finset.card_product ..,hd,Nat.cast_mul,pow_two]
      exact sub_le_self _ hsum

end
end ZilberPink.IncidenceCount

/-! Removal of small disks before choosing a Taylor center. -/

namespace ZilberPink.IncidenceCount

open Metric
noncomputable section
variable {I : Type}

def Sparse (E : Finset I) (z : I → ℂ) (H R : ℝ) : Prop :=
  ∀ a : ℂ, ∀ F ⊆ E, (∀ i ∈ F, ‖z i-a‖ < Real.exp (-R)) → H*F.card ≤ (E.card:ℝ)

theorem Sparse.select {E : Finset I} {z : I → ℂ} {H R : ℝ}
    (hs : Sparse E z H R) (hE : E.Nonempty) (hz : ∀ i ∈ E, ‖z i‖ ≤ 1)
    (hR : 1 ≤ R) (S : Finset ℂ) (hH : 2*(1+(S.card:ℝ)) ≤ H) :
    ∃ F ⊆ E, ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ closedBall w r ⊆ ball 0 3 ∧
      (∀ s ∈ S, 4*r ≤ dist w s) ∧ (∀ j ∈ F, dist (z j) w ≤ r/H) ∧
      (E.card:ℝ) ≤ 4802*(1+R)*H^3*F.card := by
  classical
  let S' := insert 0 S
  have hc : (S'.card:ℝ) ≤ 1+S.card := by
    exact_mod_cast (Finset.card_insert_le 0 S).trans_eq (Nat.add_comm ..)
  have hH' : 2 ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
  let bad a := E.filter (fun i => ‖z i-a‖ < Real.exp (-R))
  let B := S'.biUnion bad
  let E' := E \ B
  have hb (a : ℂ) : ((bad a).card:ℝ) ≤ E.card/H :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact hs a _ (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2))
  have hB : (B.card:ℝ) ≤ E.card/2 := by
    calc
      _ ≤ ∑ a ∈ S', ((bad a).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le (s:=S') (t:=bad)
      _ ≤ S'.card*(E.card/H) := by simpa using Finset.sum_le_sum (s:=S') (fun a _ => hb a)
      _ ≤ (H/2)*(E.card/H) := by gcongr;linarith
      _ = _ := by field_simp
  have h₀ : 0 < (E.card:ℝ) := Nat.cast_pos.mpr hE.card_pos
  have he : (E.card:ℝ) ≤ 2*E'.card := by
    have hbe : B ⊆ E := Finset.biUnion_subset.mpr (fun a _ => Finset.filter_subset _ _)
    have h := Finset.card_sdiff_add_card_eq_card hbe
    have h' : (E'.card:ℝ)+B.card = E.card := by exact_mod_cast h
    linarith
  have he' : E'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : 0 < (E'.card:ℝ)))
  have hd (i) (hi : i ∈ E') (s) (hs' : s ∈ S') : Real.exp (-R) ≤ ‖z i-s‖ := by
    by_contra! hh
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr
      ⟨s,hs',Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hh⟩⟩)
  obtain ⟨F,hF,i,hi,r,hr,hr',hfar,hnear,hn⟩ :=
    annulus_cluster S' E' z (Finset.mem_insert_self ..) he' hR hH'
      (fun i hi => hz i (Finset.sdiff_subset hi)) hd
  have hf : F ⊆ E := hF.trans Finset.sdiff_subset
  refine ⟨F,hf,z i,r,hr,?_,fun s hs' => ?_,fun j hj => ?_,?_⟩
  · intro x hx
    rw [mem_ball]
    have := dist_triangle x (z i) 0
    rw [dist_zero_right (z i)] at this
    linarith only [this,mem_closedBall.mp hx,hz i (hf hi),hr']
  · rw [dist_eq_norm];exact hfar s (Finset.mem_insert_of_mem hs')
  · rw [dist_eq_norm];exact hnear j hj
  calc
    _ ≤ 2*(2401*S'.card*(1+R)*H^2*F.card) := he.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    _ ≤ 2*(2401*H*(1+R)*H^2*F.card) := by gcongr;linarith
    _ = _ := by ring

end
end ZilberPink.IncidenceCount

/-!
# Sparsity of conjugates in a parameter disk

A polynomial loss in the distance comparison is absorbed by halving
the exponent in the cluster radius.
-/

namespace ZilberPink.IncidenceCount

open Real
noncomputable section

theorem sparse_conjugates (n k : ℕ) (hn : 8 ≤ n) :
    ∃ A : ℝ, ∀ H : ℝ, A ≤ H → ∀ (s : ℂ), IsIntegral ℤ s →
      (∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ H^k) → ((minpoly ℚ s).natDegree:ℝ) = H^n →
      ∀ E : Finset ℂ, (∀ x ∈ E, ∃ σ : ℂ ≃+* ℂ, σ s = x) →
      ((minpoly ℚ s).natDegree:ℝ) ≤ H*E.card →
      ∀ z : ℂ → ℂ, (∀ x ∈ E, ∀ y ∈ E, ‖x-y‖ ≤ H^k*‖z x-z y‖) →
      Sparse E z H (H^8) := by
  refine ⟨k+4,?_⟩
  intro H hH s hs hL hD E hE hsize z hz a F hF hf
  have h₄ : 4 ≤ H := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h₁ : 1 ≤ H := by linarith
  have hhigh : 4*H^6 < H^8 := by
    rw [show H^8 = H^2*H^6 by ring]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have hlow : H^2 ≤ H^6 := pow_le_pow_right₀ h₁ (by decide)
  let B := H^(k+1)
  have hB : 2 ≤ B := by
    have h : H^1 ≤ H^(k+1) := pow_le_pow_right₀ h₁ (by omega)
    rw [pow_one] at h
    exact le_trans (by linarith) h
  have hk : H^k ≤ B := pow_le_pow_right₀ h₁ (by omega)
  have hlog : 1+log B ≤ H^2 := by
    unfold B
    rw [log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [log_le_sub_one_of_pos (by linarith : 0 < H),log_nonneg h₁]
  have hex : H^k * exp (-H^8) ≤ exp (-(H^8/2)) := by
    refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
    rw [←exp_log (by linarith : 0 < B),←exp_add,exp_le_exp]
    linarith [sq_nonneg H]
  have hb := cluster_bound hs hB (fun σ => (hL σ).trans hk) F (fun x hx => hE x (hF hx))
    (R:=H^8/2) (fun x hx y hy => by
      refine (hz x (hF hx) y (hF hy)).trans ?_
      have hd := dist_triangle (z x) a (z y)
      rw [dist_comm a,dist_eq_norm,dist_eq_norm,dist_eq_norm] at hd
      have ht : ‖z x-z y‖ ≤ 2*exp (-H^8) := by linarith [hf x hx,hf y hy]
      linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ H^k),hex])
  by_contra! he
  let D : ℝ := (minpoly ℚ s).natDegree
  let f : ℝ := F.card
  have hd : D ≤ H^2*f := by
    calc
      _ ≤ H*E.card := hsize
      _ ≤ H*(H*f) := mul_le_mul_of_nonneg_left he.le (by positivity)
      _ = _ := by ring
  have hh : H^8 ≤ D := (pow_le_pow_right₀ h₁ hn).trans_eq hD.symm
  have htwo : 2 ≤ f := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < H^2)
    linarith [sq_nonneg H]
  have hi : f^2/4*H^8 ≤ f^2*H^6 := by
    calc
      _ ≤ f*(f-1)*(H^8/2) := by
        rw [show f*(f-1)*(H^8/2) = (f*(f-1)/2)*H^8 by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ D^2*(1+log B) := hb
      _ ≤ D^2*H^2 := mul_le_mul_of_nonneg_left hlog (sq_nonneg D)
      _ ≤ (H^2*f)^2*H^2 := by gcongr
      _ = _ := by ring
  have := mul_lt_mul_of_pos_left hhigh (by positivity : 0 < f^2)
  linarith only [this,hi]

end
end ZilberPink.IncidenceCount
