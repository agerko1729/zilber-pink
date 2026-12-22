import ZilberPink.CMIndexClasses
import ZilberPink.CommonPole.Counting
import ZilberPink.CommonPole.Interior
import ZilberPink.CommonPole.Logarithms

/-!
# A logarithmic cost for choosing a disk

Use a finite cover on a compact disk. Farther out, group the
points in annuli, using disks of fixed relative radius.
-/

namespace ZilberPink.IncidenceCount

open Set Metric Filter
open scoped Topology
noncomputable section
variable {q₀ : ℕ}

variable {a : Fin q₀ → ℂ → ℂ} {Λ : Finset ℕ}

private theorem compact_cover (h : ∀ c : ℂ, ∃ r > 0, ∃ M C, Fits a Λ M C (ball c r))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M C A, 0 ≤ (A:ℝ) ∧ ∀ E : Finset ℂ, (∀ i ∈ E, ‖i‖ ≤ R) →
      ∃ F ⊆ E, Fits a Λ M C (F : Set ℂ) ∧ (E.card:ℝ) ≤ A*F.card := by
  classical
  choose r hr M C hf using h
  let U := fun c => ball c (r c)
  obtain ⟨I,_,hI⟩ := (isCompact_closedBall (0:ℂ) R).elim_nhds_subcover U (fun c _ => ball_mem_nhds _ (hr c))
  have hn : I.Nonempty := by
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hI (mem_closedBall_self hR))
    exact ⟨i,hi⟩
  obtain ⟨N,hN⟩ := (I.finite_toSet.image M).bddAbove
  obtain ⟨B,hB⟩ := (I.finite_toSet.image C).bddAbove
  refine ⟨N,B,I.card,by positivity,?_⟩
  intro E hE
  let F c := E.filter (fun z => z ∈ U c)
  have hs : E ⊆ I.biUnion F := by
    intro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hI (mem_closedBall_zero_iff.mpr (hE z hz)))
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hz,hz'⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image I (fun c => (F c).card) hn
  have hc : E.card ≤ I.card * (F i).card := calc
    _ ≤ (I.biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ c ∈ I, (F c).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ I, (F i).card := Finset.sum_le_sum hm
    _ = _ := by simp
  exact ⟨F i,Finset.filter_subset _ _,(hf i).mono (fun _ hz => (Finset.mem_filter.mp hz).2)
    (hN (mem_image_of_mem M hi)) (hB (mem_image_of_mem C hi)),by exact_mod_cast hc⟩

/-- All samples in one relative disk, after a logarithmic loss. -/
private theorem outer_cover {r R C : ℝ} {M : ℕ} (hr : 0 < r)
    (h : ∀ c : ℂ, R < ‖c‖ → Fits a Λ M C {y | ‖y-c‖ ≤ r*‖c‖}) :
    ∃ A : ℝ, 0 < A ∧ ∀ B : ℝ, 2 ≤ B → ∀ E : Finset ℂ, E.Nonempty →
      (∀ i ∈ E, max 1 R < ‖i‖ ∧ ‖i‖ ≤ B) →
      ∃ F ⊆ E, Fits a Λ M C (F : Set ℂ) ∧ (E.card:ℝ) ≤ A*(1+Real.log B)*F.card := by
  let H := max 2 (1/r)
  have hH : 2 ≤ H := le_max_left ..
  have hH' : 0 < H := by linarith
  have he : 1 ≤ r*H := by
    rw [mul_comm,←div_le_iff₀ hr]
    exact le_max_right ..
  refine ⟨4802*H^2,by positivity,fun B hB E hE hnorm => ?_⟩
  have hB' : 0 < B := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ B)
  let z := fun x : ℂ => x/(B:ℂ)
  have hscale (x : ℂ) : ‖z x‖ = ‖x‖/B := by simp [z,abs_of_pos hB']
  have hz (i) (hi : i ∈ E) : ‖z i‖ ≤ 1 := by rw [hscale,div_le_one hB']; exact (hnorm i hi).2
  have hd (i) (hi : i ∈ E) (s : ℂ) (hs : s ∈ ({0}:Finset ℂ)) : Real.exp (-(1+Real.log B)) ≤ ‖z i-s‖ := by
    rw [Finset.mem_singleton.mp hs,sub_zero,hscale]
    calc
      _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
      _ = 1/B := by rw [Real.exp_neg,Real.exp_log hB',one_div]
      _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left ..).trans (hnorm i hi).1.le) hB'.le
  obtain ⟨F,hF,i,hi,t,ht,_,hsmall,hnear,hcard⟩ :=
    annulus_cluster {0} E z (by simp) hE (by linarith : 1 ≤ 1+Real.log B) hH hz hd
  have hs := hsmall 0 (by simp)
  rw [sub_zero,hscale] at hs
  have hrad : t/H ≤ r*(‖i‖/B) := by
    apply (div_le_iff₀ hH').mpr
    nlinarith only [ht,hs,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ‖i‖/B)]
  have hsub : (F:Set ℂ) ⊆ {y | ‖y-i‖ ≤ r*‖i‖} := by
    intro j hj
    have h' := (hnear j hj).trans hrad
    rw [show z j-z i = z (j-i) by simp [z,sub_div],hscale,←mul_div_assoc,div_le_div_iff_of_pos_right hB'] at h'
    exact h'
  refine ⟨F,hF,(h i ((le_max_right ..).trans_lt (hnorm i (hF hi)).1)).mono hsub le_rfl le_rfl,?_⟩
  simp only [Finset.card_singleton,Nat.cast_one,mul_one] at hcard
  refine hcard.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith only [mul_nonneg hl (sq_nonneg H)]

theorem fits_cover (h : ∀ c : ℂ, ∃ r > 0, ∃ M C, Fits a Λ M C (ball c r))
    {r R C : ℝ} {M : ℕ} (hr : 0 < r)
    (h' : ∀ c : ℂ, R < ‖c‖ → Fits a Λ M C {y | ‖y-c‖ ≤ r*‖c‖}) :
    ∃ (N : ℕ) (D A : ℝ), 0 < A ∧ ∀ B : ℝ, 2 ≤ B → ∀ E : Finset ℂ, (∀ i ∈ E, ‖i‖ ≤ B) →
      ∃ F ⊆ E, Fits a Λ N D (F:Set ℂ) ∧ (E.card:ℝ) ≤ A*(1+Real.log B)*F.card := by
  classical
  obtain ⟨N,D,U,hU,hu⟩ := compact_cover h (by positivity : 0 ≤ max 1 R)
  obtain ⟨V,hV,hv⟩ := outer_cover hr h'
  refine ⟨max N M,max D C,2*(U+V),by positivity,fun B hB E he => ?_⟩
  let S := E.filter fun x => ‖x‖ ≤ max 1 R
  let T := E.filter fun x => ¬ ‖x‖ ≤ max 1 R
  have hsum : S.card + T.card = E.card := Finset.card_filter_add_card_filter_not _
  have hl : 1 ≤ 1+Real.log B := by linarith [Real.log_nonneg (by linarith : 1 ≤ B)]
  by_cases hs : T.card ≤ S.card
  · obtain ⟨F,hF,hfit,hb⟩ := hu S (fun _ hx => (Finset.mem_filter.mp hx).2)
    refine ⟨F,hF.trans (Finset.filter_subset _ _),hfit.mono Subset.rfl (le_max_left ..) (le_max_left ..),?_⟩
    have hk : (E.card:ℝ) ≤ 2*S.card := by exact_mod_cast (show E.card ≤ 2*S.card by omega)
    have hu' : U ≤ (U+V)*(1+Real.log B) := (le_add_of_nonneg_right hV.le).trans
      (le_mul_of_one_le_right (by positivity) hl)
    linarith only [hk,hb,mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) F.card)]
  obtain ⟨F,hF,hfit,hb⟩ := hv B hB T (Finset.card_pos.mp (by omega)) fun x hx =>
    ⟨lt_of_not_ge (Finset.mem_filter.mp hx).2,he x (Finset.mem_filter.mp hx).1⟩
  refine ⟨F,hF.trans (Finset.filter_subset _ _),hfit.mono Subset.rfl (le_max_right ..) (le_max_right ..),?_⟩
  have hk : (E.card:ℝ) ≤ 2*T.card := by exact_mod_cast (show E.card ≤ 2*T.card by omega)
  linarith only [hk,hb,show 0 ≤ U*(1+Real.log B)*(F.card:ℝ) by positivity]

end
end ZilberPink.IncidenceCount

/-! Convert correspondence determinants into simultaneous height
bounds on integral matrices on a disk of periods. -/

namespace ZilberPink.IncidenceCount

open Legendre Legendre.CM Filter
noncomputable section

variable {p : ℕ} {src : Fin 2 → Fin p}

def Two (src : Fin 2 → Fin p) (a : Fin (p+2) → ℂ → ℂ) (i : ℂ) (B : ℝ) : Prop :=
  ∀ l : Fin 2, ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ B ∧ Correspondence N (a ((src l).castAdd 2) i) (a (Fin.natAdd p l) i)

private def entries : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  ((Equiv.refl (Fin 2)).prodCongr (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).trans finProdFinEquiv

def slots : Slots 8 := fun i j k => entries (i,j,k)

variable {a : Fin (p+2) → ℂ → ℂ} {i : ℂ} {B C R : ℝ}

private theorem witness (hi : Two src a i B) (τ : Fin (p+2) → ℂ) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (ht : ∀ j, C⁻¹ ≤ (τ j).im ∧ ‖τ j‖ ≤ R ∧ Delta.J (τ j)+768 = a j i) :
    ∃ w : Fin 8 → ℤ, Incidence src slots (fun j => (w j:ℂ)) τ ∧ ∀ j, ‖(w j:ℂ)‖ ≤ C*B*R^2 := by
  have h (j) : 0 < (τ j).im := (inv_pos.mpr (by linarith)).trans_le (ht j).1
  have hw (l : Fin 2) : ∃ A : MatZ, 0 < A.det ∧ (A.det:ℝ) ≤ B ∧ frac A (τ ((src l).castAdd 2)) = τ (Fin.natAdd p l) := by
    obtain ⟨N,hN,hB,he⟩ := hi l
    rw [←(ht ((src l).castAdd 2)).2.2,←(ht (Fin.natAdd p l)).2.2] at he
    obtain ⟨A,hA,hz⟩ := (correspondence_iff_frac hN (h _) (h _)).mp he
    exact ⟨A,by omega,by simpa [hA] using hB,hz⟩
  choose A hA hB he using hw
  let w (j : Fin 8) := A (entries.symm j).1 (entries.symm j).2.1 (entries.symm j).2.2
  have hw (l j k : Fin 2) : w (slots l j k) = A l j k := by simp [slots,w]
  refine ⟨w,?_,?_⟩
  · intro j
    simp only [IncidenceCount.row,hw]
    exact ⟨(div_eq_iff (row_ne (hA j) (h _))).mp (he j),row_ne (hA j) (h _)⟩
  intro n
  obtain ⟨⟨l,j,k⟩,rfl⟩ := entries.surjective n
  rw [show entries (l,j,k) = slots l j k from rfl,hw,Complex.norm_intCast]
  have hh := match_entry_bound (inv_pos.mpr (by linarith : 0 < C)) hR
    (ht ((src l).castAdd 2)).1 (ht (Fin.natAdd p l)).1 (ht ((src l).castAdd 2)).2.1 (ht (Fin.natAdd p l)).2.1 (hA l) (he l) j k
  rw [inv_inv] at hh
  exact hh.trans (by gcongr;exact hB l)

theorem Fits.population {Λ : Finset ℕ} {M n k : ℕ} {H : ℝ} {s : ℂ} {E : Finset ℂ}
    {m : ℂ} {Y : Set ℂ} (hfit : Fits a Λ M C Y) (hY : ∀ i ∈ E, i/m ∈ Y)
    (hm₁ : 1 ≤ ‖m‖) (hm₂ : ‖m‖ ≤ H^k) (hH : 2 ≤ H) (hCH : C ≤ H)
    (hi : IsIntegral ℤ s) (hd : ((minpoly ℚ s).natDegree:ℝ) = H^n)
    (hB : ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ H^k) (he : ∀ i ∈ E, ∃ σ : ℂ ≃+* ℂ, σ s = i)
    (hsize : ((minpoly ℚ s).natDegree:ℝ) ≤ H*E.card) (hm : ∀ i ∈ E, Two src a (i/m) (H^k)) :
    ∃ τ z w, Population n (3*k+5) 8 H s src slots τ z w E ∧ ∀ L ∈ Λ, Chart τ L 0 3 M C := by
  classical
  obtain ⟨hC,τ,u,hτ,hz,hp,hq⟩ := hfit
  let z (i : ℂ) := u (i/m)
  have hm₀ : 0 < ‖m‖ := zero_lt_one.trans_le hm₁
  have h₁ : 1 ≤ H := by linarith
  have hb (i) (he' : i ∈ E) : C*(1+‖i/m‖) ≤ H^(k+2) := by
    obtain ⟨σ,rfl⟩ := he i he'
    have he'' : ‖σ s/m‖ ≤ ‖σ s‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hm₁
    calc
      _ ≤ H*(2*H^k) := by gcongr;linarith [hB σ,one_le_pow₀ (n:=k) h₁]
      _ ≤ H*(H*H^k) := by gcongr
      _ = _ := by rw [pow_add];ring
  have he' (i : ℂ) : ∃ w : Fin 8 → ℤ, i ∈ E → Incidence src slots (fun j => (w j:ℂ)) (τ (z i)) ∧
      ∀ j, ‖(w j:ℂ)‖ ≤ H^(3*k+5) := by
    by_cases h : i ∈ E
    swap
    · exact ⟨0,fun h' => (h h').elim⟩
    obtain ⟨w,hw,hh⟩ := witness (hm i h) (τ (z i)) hC (one_le_pow₀ (n:=k+2) h₁)
      (fun j => ⟨(hp (i/m) (hY i h) j).1,((hp (i/m) (hY i h) j).2.1).trans (hb i h),(hp (i/m) (hY i h) j).2.2⟩)
    refine ⟨w,fun _ => ⟨hw,fun j => (hh j).trans ?_⟩⟩
    calc
      _ ≤ H*H^k*(H^(k+2))^2 := by gcongr
      _ = _ := by rw [←pow_mul,←pow_succ',←pow_add];congr 1;omega
  choose w hw using he'
  refine ⟨τ,z,w,⟨hi,hd,fun σ => (hB σ).trans (pow_le_pow_right₀ h₁ (by omega)),he,hsize,fun i hi => hz _ (hY i hi),?_,
    fun i hi => (hw i hi).2,fun i hi => (hw i hi).1⟩,hτ⟩
  intro i hi j hj
  calc
    ‖i-j‖ = ‖m‖ * ‖i/m-j/m‖ := by rw [←sub_div,norm_div,mul_div_cancel₀ _ hm₀.ne']
    _ ≤ ‖m‖ * (C*(1+‖i/m‖)*‖z i-z j‖) :=
      mul_le_mul_of_nonneg_left (hq _ (hY i hi) _ (hY j hj)) hm₀.le
    _ ≤ H^k * (H^(k+2)*‖z i-z j‖) := by gcongr;exact hb i hi
    _ ≤ _ := by
      rw [←mul_assoc,←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by omega)) (norm_nonneg _)

end
end ZilberPink.IncidenceCount

/-! Power saving on disks conflicts with a large Galois orbit. -/

namespace ZilberPink.IncidenceCount

open Legendre Legendre.CM Filter Polynomial
noncomputable section

private theorem orbit_samples (s : ℂ) (h : IsIntegral ℤ s) :
    ∃ E : Finset ℂ, E.card = (minpoly ℚ s).natDegree ∧ ∀ i ∈ E, ∃ σ : ℂ ≃+* ℂ, σ s = i := by
  classical
  have hq : IsIntegral ℚ s := h.tower_top
  let Y := (minpoly ℚ s).rootSet ℂ
  refine ⟨Y.toFinset,?_,?_⟩
  · rw [Set.toFinset_card]
    exact card_rootSet_eq_natDegree (K:=ℂ) (minpoly.irreducible hq).separable (IsAlgClosed.splits _)
  intro i hi
  have he := (minpoly.monic hq).mem_rootSet.mp (Set.mem_toFinset.mp hi)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h,aeval_map_algebraMap] at he
  exact automorphism_of_integral_root h ⟨_,minpoly.monic h,he⟩ he

private theorem absorb_cover (A : ℝ) (hA : 0 < A) (k : ℕ) :
    ∀ᶠ H : ℝ in atTop, A*(1+Real.log (H^k)) ≤ H := by
  have h := (Real.isLittleO_pow_log_id_atTop (n:=1)).bound (by positivity : 0 < 1/(2*A*(k+1)))
  filter_upwards [h,eventually_ge_atTop (max 1 (2*A))] with H hH hh
  rw [max_le_iff] at hh
  have hl := Real.log_nonneg hh.1
  simp only [pow_one,id_eq,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (zero_le_one.trans hh.1)] at hH
  rw [one_div,le_inv_mul_iff₀ (by positivity)] at hH
  rw [Real.log_pow]
  nlinarith only [hH,hh.2,mul_nonneg hA.le hl]

/-- Analytic continuation and a logarithmic expansion at infinity
are the only inputs about the family in the counting estimate. -/
structure ModularFamily {n : ℕ} (a : Fin n → ℂ → ℂ) : Prop where
  analytic : ∀ i x, AnalyticAt ℂ (a i) x
  independent : GermFree a
  expansion : ∃ p : Fin n → ℕ, CuspParam a p

variable {p : ℕ}

private theorem no_large (src : Fin 2 → Fin p) {a : Fin (p+2) → ℂ → ℂ} (ha : ModularFamily a) (k : ℕ) (hk : 0 < k) :
    ∃ B : ℝ, ∀ H : ℝ, B ≤ H → ∀ s m : ℂ, 1 ≤ ‖m‖ → ‖m‖ ≤ H^k → IsIntegral ℤ s →
      ((minpoly ℚ s).natDegree:ℝ) = H^levels (2^8) →
      (∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ H^k ∧ Two src a (σ s/m) (H^k)) → False := by
  classical
  obtain ⟨Λ,hΛ⟩ := power_saving p 8 (3*k+5)
  obtain ⟨d,hp⟩ := ha.expansion
  obtain ⟨r,hr,R,M,C,hc⟩ := fits_cusp hp ha.independent Λ
  obtain ⟨N,D,A,hA,hfit⟩ := fits_cover (fits_interior ha.analytic ha.independent Λ) hr hc
  obtain ⟨T,hT⟩ := hΛ N D
  obtain ⟨U,hU⟩ := eventually_atTop.mp (absorb_cover A hA k)
  refine ⟨max (max 2 D) (max T U),fun H hH s m hm₁ hm₂ hi hd h => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨E,he,ho⟩ := orbit_samples s hi
  have hm : m ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hm₁)
  let E' := E.image fun i => i/m
  have hE' : E'.card = E.card :=
    Finset.card_image_of_injective _ (fun _ _ hh => (div_left_inj' hm).mp hh)
  have hb (i) (he' : i ∈ E') : ‖i‖ ≤ H^k := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨σ,rfl⟩ := ho j hj
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) hm₁).trans (h σ).1
  have hp : 2 ≤ H^k := hH.1.1.trans (le_self_pow₀ (by linarith [hH.1.1]) hk.ne')
  obtain ⟨F,hF,hf,hs⟩ := hfit (H^k) hp E' hb
  let G := F.image fun i => i*m
  have hG : G.card = F.card :=
    Finset.card_image_of_injective _ (fun _ _ hh => mul_right_cancel₀ hm hh)
  have hsub (i) (hi : i ∈ G) : i ∈ E ∧ i/m ∈ F := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (hF hj)
    simpa only [div_mul_cancel₀ _ hm] using And.intro ht hj
  have hc' : ((minpoly ℚ s).natDegree:ℝ) ≤ H*G.card := by
    rw [←he,←hE',hG]
    exact hs.trans (mul_le_mul_of_nonneg_right (hU H hH.2.2) (by positivity))
  have hw (i) (hi : i ∈ G) : Two src a (i/m) (H^k) := by
    obtain ⟨σ,rfl⟩ := ho i (hsub i hi).1
    exact (h σ).2
  obtain ⟨τ,z,w,hp',ht⟩ := hf.population (fun i hi => (hsub i hi).2)
    hm₁ hm₂ hH.1.1 hH.1.2 hi hd (fun σ => (h σ).1)
    (fun i hi => ho i (hsub i hi).1) hc' hw
  exact hT hH.2.1 hp' ht

theorem bound_scaled_degree (src : Fin 2 → Fin p) {a : Fin (p+2) → ℂ → ℂ} (ha : ModularFamily a) (C : ℝ) (k : ℕ) :
    ∃ b : ℕ, ∀ s m : ℂ, 1 ≤ ‖m‖ → ‖m‖ ≤ C*((minpoly ℚ s).natDegree:ℝ)^k →
      IsIntegral ℤ s →
      (∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ C*((minpoly ℚ s).natDegree:ℝ)^k ∧
        Two src a (σ s/m) (C*((minpoly ℚ s).natDegree:ℝ)^k)) → (minpoly ℚ s).natDegree ≤ b := by
  let n := levels (2^8)
  have hn : n ≠ 0 := pow_ne_zero _ (by decide : 16 ≠ 0)
  obtain ⟨B,hB⟩ := no_large src ha (n*k+1) (by omega)
  let V := max 2 (max B C)
  have hV : 0 ≤ V := le_trans (by norm_num) (le_max_left ..)
  obtain ⟨b,hb⟩ := exists_nat_gt (V^n)
  refine ⟨b,fun s m hm₁ hm₂ hi hs => ?_⟩
  let D : ℝ := (minpoly ℚ s).natDegree
  let H := D^((n:ℝ)⁻¹)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hH : 0 ≤ H := Real.rpow_nonneg hD _
  have he : H^n = D := Real.rpow_inv_natCast_pow hD hn
  have hu : H ≤ V := by
    by_contra! hu
    have hC : C ≤ H := (le_max_right ..).trans ((le_max_right ..).trans hu.le)
    have ht : C*D^k ≤ H^(n*k+1) := by
      rw [pow_succ',pow_mul,he]
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    apply hB H ((le_max_left ..).trans ((le_max_right ..).trans hu.le)) s m hm₁ (hm₂.trans ht) hi he.symm
    intro σ
    refine ⟨(hs σ).1.trans ht,fun j => ?_⟩
    obtain ⟨N,hN,hM,hr⟩ := (hs σ).2 j
    exact ⟨N,hN,hM.trans ht,hr⟩
  have hh : D ≤ b := he ▸ (pow_le_pow_left₀ hH hu n).trans hb.le
  exact Nat.cast_le.mp hh

end
end ZilberPink.IncidenceCount
