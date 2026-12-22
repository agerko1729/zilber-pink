import ZilberPink.PointBounds.Taylor
import ZilberPink.CommonPole.Counting

/-!
Bounds for a compact family of vectors of analytic functions.
To bound their sizes below near any center, test M+1 points.
A nonzero row has at most M zeros in the chart.
-/

namespace ZilberPink.IncidenceCount

open Metric CauchyJet
noncomputable section

variable {q L M : ℕ} {C : ℝ} {x : ℂ → Fin q → ℂ} {U : Type} [Fintype U]
private def offset (i : Fin (M+1)) : ℂ := (i.val:ℂ)/(2*(M+1))

private theorem small_offset (i : Fin (M+1)) : ‖offset i‖ ≤ 1/2 := by
  rw [offset,show (2:ℂ)*(M+1) = ↑(2*(M+1):ℕ) by push_cast;rfl,norm_div,norm_natCast,norm_natCast]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [div_le_iff₀ (by positivity)]
  have : (i.val:ℝ) < (M:ℝ)+1 := by exact_mod_cast i.isLt
  linarith

private theorem offset_injective : Function.Injective (offset (M:=M)) := by
  have hn : (2:ℂ)*(M+1) ≠ 0 := by exact_mod_cast (by omega : 2*(M+1) ≠ 0)
  intro i j he
  apply Fin.ext
  exact Nat.cast_injective ((div_left_inj' hn).mp he)

def Effective (P p : ℝ) (g : ℂ → U → ℂ) : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 3/2 → DiskBound (fun z => g (t+z)) 1 P ∧ ∃ z, ‖z‖ ≤ 1/2 ∧ p ≤ ‖g (t+z)‖

theorem compact_effective {W : Type} [TopologicalSpace W] {P : Set W} (hc : IsCompact P)
    (F : W → ℂ → U → ℂ)
    (hcont : ∀ c ∈ P, ∀ z ∈ ball (0:ℂ) 3, ContinuousAt (fun a : W × ℂ => F a.1 a.2) (c,z))
    (han : ∀ c ∈ P, ∀ j, AnalyticOnNhd ℂ (fun z => F c z j) (ball 0 3))
    (hrel : ∀ c ∈ P, ∃ j, Relative (fun z => F c z j) 0 3 M C) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ c ∈ P, Effective B b (F c) := by
  classical
  by_cases hp : P.Nonempty
  swap
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun c hc => (hp ⟨c,hc⟩).elim⟩
  let R := closedBall (0:ℂ) (5/2)
  let D := closedBall (0:ℂ) (3/2)
  have hR : R ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have hdr (t : ℂ) (ht : t ∈ D) (z : ℂ) (hz : ‖z‖ ≤ 1) : t+z ∈ R :=
    mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans (by linarith [mem_closedBall_zero_iff.mp ht]))
  let g (p : W × ℂ) := ‖F p.1 p.2‖
  let f (p : W × ℂ) := ‖fun i : Fin (M+1) => F p.1 (p.2+offset i)‖
  have hg : ContinuousOn g (P ×ˢ R) := fun p hp => (hcont p.1 hp.1 _ (hR hp.2)).norm.continuousWithinAt
  have hf : ContinuousOn f (P ×ˢ D) := by
    intro p hp
    refine ContinuousAt.continuousWithinAt (ContinuousAt.norm (continuousAt_pi.mpr (fun i => ?_)))
    have h' : ContinuousAt (fun v : W × ℂ => (v.1,v.2+offset i)) p := by fun_prop
    have h'' := hcont p.1 hp.1 _ (hR (hdr _ hp.2 _ ((small_offset i).trans (by norm_num))))
    have hc := h''.comp_of_eq h' rfl
    exact hc
  have hne (p : W × ℂ) (hpd : p ∈ P ×ˢ D) : 0 < f p := by
    obtain ⟨j,S,hS,hs⟩ := hrel p.1 hpd.1
    let a (i : Fin (M+1)) := p.2+offset i
    have hi : Function.Injective a := fun _ _ he => offset_injective (add_left_cancel he)
    obtain ⟨i,hi'⟩ : ∃ i, a i ∉ S := by
      by_contra! hh
      have hh' : Finset.univ.image a ⊆ S := Finset.image_subset_iff.mpr (fun i _ => hh i)
      have := Finset.card_le_card hh'
      rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at this
      omega
    have ha := hR (hdr _ hpd.2 _ ((small_offset i).trans (by norm_num)))
    have hz := (hs (a i) ha (a i) ha (fun u hu => by
      rw [dist_self,mul_zero,dist_pos]
      exact fun he => hi' (he.symm ▸ hu))).1
    exact norm_pos_iff.mpr (fun he => hz (congrFun (congrFun he i) j))
  obtain ⟨p,_,hmax⟩ := (hc.prod (isCompact_closedBall ..)).exists_isMaxOn
    (hp.prod (show R.Nonempty from ⟨0,mem_closedBall_self (by norm_num)⟩)) hg
  obtain ⟨v,hv,hmin⟩ := (hc.prod (isCompact_closedBall ..)).exists_isMinOn
    (hp.prod (show D.Nonempty from ⟨0,mem_closedBall_self (by norm_num)⟩)) hf
  refine ⟨g p+1,f v,by unfold g;positivity,hne v hv,fun c hc' t ht => ?_⟩
  have hp' : c ∈ P := hc'
  have ht' : t ∈ D := mem_closedBall_zero_iff.mpr ht
  refine ⟨⟨zero_lt_one,fun z hz => analyticAt_pi_iff.mpr (fun j => ?_),fun z hz => ?_⟩,?_⟩
  · exact (han c hc' j _ (hR (hdr _ ht' z hz))).comp_of_eq (analyticAt_const.add analyticAt_id) rfl
  · exact (hmax (show (c,t+z) ∈ P ×ˢ R from ⟨hp',hdr _ ht' z hz⟩)).trans (le_add_of_nonneg_right zero_le_one)
  by_contra! hn
  have hh := hmin (show (c,t) ∈ P ×ˢ D from ⟨hp',ht'⟩)
  exact hh.not_gt ((pi_norm_lt_iff (hne v hv)).mpr (fun i => hn _ (small_offset i)))

end
end ZilberPink.IncidenceCount

/-! The covering cost depends only on relative distances to one puncture. -/

namespace ZilberPink.IncidenceCount

open Metric
noncomputable section

variable {I : Type} {S : Finset ℂ} {E : Finset I} {z : I → ℂ} {a : ℂ} {R H : ℝ}

private theorem scaled_annulus (hE : E.Nonempty) (hH : 2 ≤ H) (hR : 1 ≤ R)
    (hz : ∀ i ∈ E, ‖z i‖ ≤ 1)
    (ha : ∀ i ∈ E, 0 < ‖z i-a‖ ∧ ‖z i-a‖ ≤ 1 ∧ ∀ s ∈ S, ‖z i-a‖ ≤ ‖z i-s‖)
    (hd : ∀ i ∈ E, ∀ j ∈ E, Real.exp (-R)*‖z i-a‖ ≤ ‖z j-a‖) :
    ∃ F ⊆ E, ∃ w : ℂ, ∃ r : ℝ, 0 < r ∧ closedBall w r ⊆ ball 0 3 ∧
      (∀ s ∈ S, 4*r ≤ dist w s) ∧ (∀ j ∈ F, dist (z j) w ≤ r/H) ∧
      (E.card:ℝ) ≤ 2401*(1+R)*H^2*F.card := by
  classical
  obtain ⟨p,hp,hp'⟩ := E.exists_max_image (fun i => ‖z i-a‖) hE
  let D := ‖z p-a‖
  have hD : 0 < D := (ha p hp).1
  let v i := (z i-a)/(D:ℂ)
  have hv i : ‖v i‖ = ‖z i-a‖ / D := by simp [v,abs_of_pos hD]
  obtain ⟨F,hF,i,hi,r,hr,hr',hf,hn,hc⟩ := annulus_cluster {0} E v (by simp) hE hR hH
    (fun i hi => by rw [hv,div_le_one hD];exact hp' i hi)
    (fun i hi s hs => by rw [Finset.mem_singleton.mp hs,sub_zero,hv,le_div_iff₀ hD];exact hd p hp i hi)
  have he : r*D ≤ 1 := mul_le_one₀ hr' hD.le (ha p hp).2.1
  refine ⟨F,hF,z i,r*D,mul_pos hr hD,?_,?_,?_,by simpa using hc⟩
  · intro x hx
    rw [mem_ball]
    have := dist_triangle x (z i) 0
    rw [dist_zero_right (z i)] at this
    linarith only [this,mem_closedBall.mp hx,hz i (hF hi),he]
  · intro u hu
    have hh := hf 0 (by simp)
    rw [sub_zero,hv,le_div_iff₀ hD,mul_assoc] at hh
    rw [dist_eq_norm]
    exact hh.trans ((ha i (hF hi)).2.2 u hu)
  intro j hj
  have hh := hn j hj
  rw [show v j - v i = (z j - z i)/(D:ℂ) by unfold v;ring,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hD,div_le_iff₀ hD] at hh
  rw [dist_eq_norm]
  exact hh.trans_eq (by ring)

private theorem large_label {J : Type} (E : Finset I) (hE : E.Nonempty) (A : Finset J) (b : I → J)
    (hb : ∀ i ∈ E, b i ∈ A) :
    ∃ F ⊆ E, F.Nonempty ∧ ∃ c ∈ A, (∀ i ∈ F, b i = c) ∧ (E.card:ℝ) ≤ A.card*F.card := by
  classical
  have hA : A.Nonempty := by obtain ⟨i,hi⟩ := hE;exact ⟨b i,hb i hi⟩
  have ht : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have he : (0:ℝ) < E.card := by exact_mod_cast hE.card_pos
  obtain ⟨c,hc,h⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hb hA
    (show A.card • ((E.card:ℝ)/A.card) ≤ E.card by rw [nsmul_eq_mul,mul_div_cancel₀ _ ht.ne'])
  let F := E.filter (fun i => b i = c)
  have hF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (div_pos he ht).trans_le h)
  refine ⟨F,Finset.filter_subset _ _,hF,c,hc,fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  exact ((div_le_iff₀ ht).mp h).trans_eq (mul_comm ..)

end
end ZilberPink.IncidenceCount

/-!
Partition at the nearest exceptional point by the dominant or
comparable Taylor orders. A third class covers macroscopic radii.
-/

namespace ZilberPink.IncidenceCount

open Metric CauchyJet
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {I : Type} {E : Finset I} {z : I → ℂ} {K : ℕ} {β R : ℝ}

private abbrev Label (K : ℕ) := Unit ⊕ Unit ⊕ Fin K ⊕ (Fin K × Fin K)

private def suitable (f : ℂ → V) (β d : ℝ) : Label K → Prop
  | .inl _ => d = 0
  | .inr (.inl _) => β < d
  | .inr (.inr (.inl m)) => 0 < d ∧ d ≤ β ∧ Dominant f β d m
  | .inr (.inr (.inr m)) => 0 < d ∧ ComparableOrders f β d m.1 m.2

private theorem choose_scale (hE : E.Nonempty) (S : Finset ℂ) (hz : ∀ i ∈ E, ‖z i‖ ≤ 1)
    (he : Set.InjOn z E) (f : ℂ → ℂ → V) (hK : ∀ a : ℂ, ‖a‖ ≤ 3/2 → ∃ j : Fin K, 0 < ‖coefficient (f a) j‖)
    (hβ : 0 < β) (hu : β ≤ 1/2) (hr : 0 ≤ R) (hb : -R ≤ 2*Real.log β)
    (hs : (S.card+1)*(2+K+K*K) < E.card) :
    ∃ F ⊆ E, F.Nonempty ∧ (E.card:ℝ) ≤ ((S.card:ℝ)+1)*(2+K+K*K)*F.card ∧
      ∃ a : ℂ, (∀ i ∈ F, 0 < ‖z i-a‖ ∧ ‖z i-a‖ ≤ 1 ∧ ∀ s ∈ S, ‖z i-a‖ ≤ ‖z i-s‖) ∧
        ((∀ i ∈ F, ∀ j ∈ F, Real.exp (-R)*‖z i-a‖ ≤ ‖z j-a‖) ∨
         (‖a‖ ≤ 3/2 ∧ ∃ m : Fin K, ∀ i ∈ F, ‖z i-a‖ ≤ β ∧ Dominant (f a) β ‖z i-a‖ m)) := by
  classical
  let S' := insert 0 S
  choose p hp hp' using fun i => S'.exists_min_image (fun s => ‖z i-s‖) ⟨0,Finset.mem_insert_self ..⟩
  have hnear (i) (hi : i ∈ E) (u : ℂ) (hv : ‖z i-u‖ ≤ β) : ‖u‖ ≤ 3/2 := by
    linarith [norm_sub_norm_le u (z i),norm_sub_rev u (z i),hz i hi]
  have hlabel (i) : ∃ t : Label K, i ∈ E → suitable (f (p i)) β ‖z i-p i‖ t := by
    by_cases hi : i ∈ E
    swap
    · exact ⟨.inl (),fun h => (hi h).elim⟩
    by_cases he' : ‖z i-p i‖ = 0
    · exact ⟨.inl (),fun _ => he'⟩
    have hv := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he')
    by_cases ht : ‖z i-p i‖ ≤ β
    swap
    · exact ⟨.inr (.inl ()),fun _ => lt_of_not_ge ht⟩
    rcases jet_cases (hK _ (hnear i hi _ ht)) hv hβ (by linarith) with ⟨m,hm⟩|⟨m,n,hm⟩
    · exact ⟨.inr (.inr (.inl m)),fun _ => ⟨hv,ht,hm⟩⟩
    exact ⟨.inr (.inr (.inr (m,n))),fun _ => ⟨hv,hm⟩⟩
  choose t ht using hlabel
  let A := S' ×ˢ (Finset.univ : Finset (Label K))
  obtain ⟨F,hF,hF',⟨a,k⟩,_,hg,hc⟩ := large_label E hE A (fun i => (p i,t i))
    (fun i _ => Finset.mem_product.mpr ⟨hp i,Finset.mem_univ _⟩)
  have hA : A.card ≤ (S.card+1)*(2+K+K*K) := by
    have hm : Fintype.card (Label K) = 2+K+K*K := by simp [Label]; omega
    rw [show A.card = S'.card * Fintype.card (Label K) by simp [A],hm]
    exact Nat.mul_le_mul_right _ (Finset.card_insert_le ..)
  have hc' : (E.card:ℝ) ≤ ((S.card:ℝ)+1)*(2+K+K*K)*F.card :=
    hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity))
  refine ⟨F,hF,hF',hc',a,?_⟩
  have hm (i) (hi : i ∈ F) := Prod.mk.inj (hg i hi)
  have hv (i) (hi : i ∈ F) : suitable (f a) β ‖z i-a‖ k := by
    rw [←(hm i hi).1,←(hm i hi).2]
    exact ht i (hF hi)
  have hi (i) (hi : i ∈ F) : ‖z i-a‖ ≤ 1 ∧ ∀ s ∈ S, ‖z i-a‖ ≤ ‖z i-s‖ := by
    rw [←(hm i hi).1]
    exact ⟨(hp' i 0 (Finset.mem_insert_self ..)).trans (by simpa using hz i (hF hi)),
      fun s hs => hp' i s (Finset.mem_insert_of_mem hs)⟩
  rcases k with _|_|m|⟨m,n⟩
  · have hv' (i) (hi : i ∈ F) : z i = a := sub_eq_zero.mp (norm_eq_zero.mp (hv i hi))
    have hh : F.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
      he (hF hi) (hF hj) ((hv' i hi).trans (hv' j hj).symm))
    have hh' : E.card ≤ A.card*F.card := by exact_mod_cast hc
    exact ((hA.trans_lt hs).not_ge (hh'.trans (by simpa using Nat.mul_le_mul_left A.card hh))).elim
  · refine ⟨fun i h => ⟨hβ.trans (hv i h),hi i h⟩,.inl (fun i h j g => ?_)⟩
    have hh : Real.exp (-R) ≤ β := by
      rw [←Real.exp_log hβ,Real.exp_le_exp]
      linarith [Real.log_nonpos hβ.le (by linarith)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hi i h).1).trans (hh.trans (hv j g).le)
  · obtain ⟨i,h⟩ := hF'
    exact ⟨fun i h => ⟨(hv i h).1,hi i h⟩,.inr ⟨hnear i (hF h) _ (hv i h).2.1,m,fun j g => (hv j g).2⟩⟩
  exact ⟨fun i h => ⟨(hv i h).1,hi i h⟩,.inl (fun i h j g =>
    (hv i h).2.ratio (hv j g).2 (hv i h).1 (hv j g).1 hβ hr hb)⟩

end
end ZilberPink.IncidenceCount

namespace ZilberPink.IncidenceCount

open Real
noncomputable section

private theorem scale_budget (n m : ℕ) (D A : ℝ) (hA : 1 ≤ A) :
    ∃ B : ℝ, ∀ H : ℝ, B ≤ H → ∃ β : ℝ, 0 < β ∧ β ≤ 1/2 ∧ -H^2 ≤ 2*log β ∧
      (m:ℝ)^(m+1) * (H^n)^(m+1) * (D*β) < 1 ∧ A < H^15 ∧ A*(2401*(1+H^2)*H^2) ≤ H^15 := by
  let t := n*(m+1)+1
  let c := (m:ℝ)^(m+1)*D
  refine ⟨max (4802*A) (max (2*t) (c+1)),fun H hH => ?_⟩
  have h₀ := (le_max_left ..).trans hH
  have ht : 2*(t:ℝ) ≤ H := (le_max_left ..).trans ((le_max_right ..).trans hH)
  have hc : c < H := (lt_add_one _).trans_le ((le_max_right ..).trans ((le_max_right ..).trans hH))
  have hH' : 2 ≤ H := by linarith
  have h : 1 ≤ H := by linarith
  let β := (H^t)⁻¹
  have hβ : 0 < β := by unfold β;positivity
  refine ⟨β,hβ,?_,?_,?_,?_,?_⟩
  · rw [one_div]
    exact inv_anti₀ (by norm_num) (hH'.trans (le_self_pow₀ h (by unfold t;omega)))
  · rw [show β = (H^t)⁻¹ from rfl,log_inv,log_pow]
    have hl : log H ≤ H := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hv := mul_le_mul ht hl (log_nonneg h) (by linarith)
    linarith only [hv]
  · rw [show (m:ℝ)^(m+1) * (H^n)^(m+1) * (D*β) = c/H by
      unfold c β t
      rw [pow_succ H (n*(m+1)),pow_mul]
      field_simp]
    exact (div_lt_one (by linarith)).mpr hc
  · exact (by linarith : A < H).trans_le (le_self_pow₀ h (by norm_num))
  calc
    _ ≤ A*(2401*(2*H^2)*H^2) := by gcongr;linarith [one_le_pow₀ (n:=2) h]
    _ = (4802*A)*H^4 := by ring
    _ ≤ H*H^4 := by gcongr
    _ = H^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ h (by norm_num)

end
end ZilberPink.IncidenceCount

/-!
One counting step without a separation hypothesis. Distinctness
is used only to discard points equal to an exceptional center.
The threshold depends only on the uniform estimates for the chart family.
-/

namespace ZilberPink.IncidenceCount

open Metric CauchyJet
noncomputable section

variable {q L M : ℕ} {C : ℝ} {x : ℂ → Fin q → ℂ} {U : Type} [Fintype U] [DecidableEq U]

theorem uniform_advance (P p C : ℝ) (hp : 0 < p) (hC : 1 ≤ C)
    (hm : 0 < Fintype.card U)
    (n T Q : ℕ) (ht : 2*(T*(4*n+1)) ≤ Fintype.card U) :
    ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (Y : U → I → ℤ),
      H^15 ≤ (E.card:ℝ) → Set.InjOn z E → (∀ i ∈ E, ‖z i‖ ≤ 1) →
      (∀ j i, i ∈ E → ‖(Y j i:ℂ)‖ ≤ H^n) →
      (∃ g : ℂ → U → ℂ, Effective P p g ∧ ∀ i ∈ E, ∑ j, g (z i) j * (Y j i:ℂ) = 0) →
      (∃ S : Finset ℂ, S.card ≤ Q ∧ ∀ w r, 0 < r → closedBall w r ⊆ ball 0 3 →
        (∀ a ∈ S, 4*r ≤ dist w a) → ∀ s : Finset U, T < s.card →
        Eliminate (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) s w r (C^2)) →
      ∃ F ⊆ E, (E.card : ℝ) ≤ H^15*F.card ∧ ¬LinearIndependent ℂ (fun j (i : F) => (Y j i.val:ℂ)) := by
  classical
  obtain ⟨K,u,hu,hjet⟩ := uniform_coefficient (V:=U → ℂ) P p hp
  let m := Fintype.card U
  let A := ((Q:ℝ)+1)*(2+K+K*K)
  let D := 64*((m:ℝ)+1)^2*(2*m*eliminationBound m (C^2))
  have hA : 1 ≤ A := by
    unfold A
    apply one_le_mul_of_one_le_of_one_le <;> nlinarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) Q]
  obtain ⟨B,hB⟩ := scale_budget n m (K+2*P/u) A hA
  refine ⟨max B (max 2 (D+1)),?_⟩
  rintro H hH I E z Y he hi hz hy ⟨g,hg,hg'⟩ ⟨S,hS,hS'⟩
  have h₂ : 2 ≤ H := (le_max_left ..).trans ((le_max_right ..).trans hH)
  have h₁ : 1 ≤ H := by linarith
  have hD : D < H := (lt_add_one _).trans_le ((le_max_right ..).trans ((le_max_right ..).trans hH))
  obtain ⟨β,hβ,hhalf,hlog,hsmall,hsize,hcost⟩ := hB H ((le_max_left ..).trans hH)
  let f (w t : ℂ) := g (w+t)
  have hf (w) (hw : ‖w‖ ≤ 3/2) : DiskBound (f w) 1 P ∧ ∃ j : Fin K, u ≤ ‖coefficient (f w) j‖ := by
    obtain ⟨h,h'⟩ := hg w hw
    exact ⟨h,hjet _ h h'⟩
  have hK (w) (hw : ‖w‖ ≤ 3/2) : ∃ j : Fin K, 0 < ‖coefficient (f w) j‖ := by
    obtain ⟨j,h⟩ := (hf w hw).2
    exact ⟨j,hu.trans_le h⟩
  have hrel (w) (i : I) (hi : i ∈ E) : ∑ j, f w (z i-w) j * (Y j i:ℂ) = 0 := by
    simpa [f] using hg' i hi
  have hs : ((S.card:ℝ)+1)*(2+K+K*K) ≤ A := by unfold A;gcongr
  have hE : (S.card+1)*(2+K+K*K) < E.card := by exact_mod_cast hs.trans_lt (hsize.trans_le he)
  obtain ⟨F,hF,hF',ha,w,hw,hcase⟩ := choose_scale (Finset.card_pos.mp (by omega)) S hz hi f hK hβ hhalf
    (sq_nonneg H) hlog hE
  have hcF : (E.card:ℝ) ≤ A*F.card := ha.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  rcases hcase with hscale|⟨hw',l,hl⟩
  · obtain ⟨G,hG,t,r,hr,hr',hfar,hnear,hgain⟩ := scaled_annulus hF' h₂ (one_le_pow₀ h₁)
      (fun i hi => hz i (hF hi)) hw hscale
    have htG := hG.trans hF
    refine ⟨G,htG,?_,?_⟩
    · refine hcF.trans ((mul_le_mul_of_nonneg_left hgain (by linarith)).trans ?_)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (by positivity)
    have h : Reduces (fun i : G => z i.val) (fun j (i : G) => (Y j i.val:ℂ)) t r (C^2) T := by
      intro s hs
      obtain ⟨j,hj,g,hg,hb,he⟩ := hS' t r hr hr' hfar s hs
      exact ⟨j,hj,g,fun l _ v hv => ⟨hg l v hv,hb l v hv⟩,fun i => he ⟨i,htG i.property⟩
        ((hnear i i.property).trans (div_le_self hr.le h₁))⟩
    exact h.dependent (one_le_pow₀ hC) hr h₂ hm ht hD
      (fun i => hnear i i.property) (fun j i => hy j i (htG i.property))
  refine ⟨F,hF,hcF.trans (mul_le_mul_of_nonneg_right hsize.le (by positivity)),?_⟩
  exact dominant_dependent (hf w hw').1 hu (hf w hw').2 (fun j (i : F) => Y j i.val)
    (fun i : F => z i.val-w) l hF'.to_subtype (one_le_pow₀ h₁) hhalf
    (fun j i => hy j i (hF i.property)) (fun i => ⟨(hw i i.property).1,hl i i.property⟩)
    (fun i => hrel w i (hF i.property)) hsmall

end
end ZilberPink.IncidenceCount

namespace ZilberPink.IncidenceCount

open Metric CauchyJet
noncomputable section

variable {q L M : ℕ} {C : ℝ} {x : ℂ → Fin q → ℂ} {U : Type} [Fintype U]
local notation "W" => (U → Box q L → ℂ)

def forms (x : ℂ → Fin q → ℂ) (c : W) (z : ℂ) (i : U) := form x (c i) z

omit [Fintype U] in
private theorem Chart.forms_cont (h : Chart x L 0 3 M C) (c : W) {z : ℂ} (hz : z ∈ ball 0 3) :
    ContinuousAt (fun p : W × ℂ => forms x p.1 p.2) (c,z) := by
  classical
  have ha (e : Box q L) : ContinuousAt (fun t => mon (x t) e) z := by
    have he : (fun t => mon (x t) e) = form x (fun j => if j = e then 1 else 0) := by
      funext t; simp [form]
    rw [he]
    exact (h.analytic _ z hz).continuousAt
  refine continuousAt_pi.mpr (fun i => ?_)
  unfold forms form
  refine tendsto_finsetSum _ fun e _ => ?_
  have h₁ : ContinuousAt (fun p : W × ℂ => p.1 i e) (c,z) := by fun_prop
  have h₂ : ContinuousAt (fun p : W × ℂ => mon (x p.2) e) (c,z) :=
    (ha e).comp_of_eq continuous_snd.continuousAt rfl
  exact h₁.mul h₂

theorem Chart.forms_bounds (h : Chart x L 0 3 M C) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ (c : W), ‖c‖ = 1 → ∀ t : ℂ, ‖t‖ ≤ 3/2 →
      DiskBound (fun z => forms x c (t+z)) 1 B ∧ ∃ z, ‖z‖ ≤ 1/2 ∧ b ≤ ‖forms x c (t+z)‖ := by
  classical
  let P := sphere (0 : W) 1
  have hr (a : W) (ha : a ∈ P) : ∃ j, Relative (fun z => forms x a z j) 0 3 M C := by
    obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra! he
      have hv := mem_sphere_zero_iff_norm.mp ha
      rw [show a = 0 from funext he,norm_zero] at hv
      exact zero_ne_one hv
    exact ⟨j,h.relative (a j) hj⟩
  obtain ⟨B,b,hB,hb,he⟩ := compact_effective (P:=P) (isCompact_sphere ..) (forms x)
    (fun a _ z hz => h.forms_cont a hz) (fun a _ j => h.analytic (a j)) hr
  exact ⟨B,b,hB,hb,fun a ha => he a (mem_sphere_zero_iff_norm.mpr ha)⟩

variable [DecidableEq U]

theorem Chart.dense_advance (hchart : Chart x L 0 3 M C)
    (n T Q : ℕ) (ht : 2*(T*(4*n+1)) ≤ Fintype.card U) :
    ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (Y : U → I → ℤ),
      H^15 ≤ (E.card:ℝ) → Set.InjOn z E → (∀ i ∈ E, ‖z i‖ ≤ 1) →
      (∀ j i, i ∈ E → ‖(Y j i:ℂ)‖ ≤ H^n) →
      (∃ c : U → Box q L → ℂ, c ≠ 0 ∧ ∀ i ∈ E, ∑ j, form x (c j) (z i) * (Y j i:ℂ) = 0) →
      (∃ S : Finset ℂ, S.card ≤ Q ∧ ∀ w r, 0 < r → closedBall w r ⊆ ball 0 3 →
        (∀ a ∈ S, 4*r ≤ dist w a) → ∀ s : Finset U, T < s.card →
        Eliminate (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) s w r (C^2)) →
      ∃ F ⊆ E, (E.card : ℝ) ≤ H^15*F.card ∧ ¬LinearIndependent ℂ (fun j (i : F) => (Y j i.val:ℂ)) := by
  classical
  obtain ⟨P,p,hP,hp,hform⟩ := hchart.forms_bounds (U:=U)
  by_cases hm : 0 < Fintype.card U
  swap
  · refine ⟨1,?_⟩
    rintro H hH I E z Y _ _ _ _ ⟨c,hc,_⟩ _
    have he : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
    exact (hc (funext (fun i => (he.false i).elim))).elim
  obtain ⟨B,hB⟩ := uniform_advance P p C hp hchart.one_le hm n T Q ht
  refine ⟨B,?_⟩
  rintro H hH I E z Y hE hi hz hy ⟨c,hc,hc'⟩ hS
  let v : ℂ := ‖c‖
  let b := v⁻¹ • c
  have hb : ‖b‖ = 1 := by simp [b,norm_smul,v,hc]
  refine hB H hH I E z Y hE hi hz hy ⟨forms x b,hform b hb,fun i hi => ?_⟩ hS
  have h (j) : forms x b (z i) j = v⁻¹ * form x (c j) (z i) := by
    simp [forms,b,form,Finset.mul_sum,mul_assoc]
  simp only [h,mul_assoc,←Finset.mul_sum,hc' i hi,mul_zero]

end
end ZilberPink.IncidenceCount
