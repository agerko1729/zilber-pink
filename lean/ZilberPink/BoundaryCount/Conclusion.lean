import ZilberPink.BoundaryCount.Charts
import ZilberPink.BoundaryCount.Coordinates
import ZilberPink.BoundaryCount.Strip
import ZilberPink.BoundaryCount.Witness

/-!
# Global counting of grading certificates on period curves

The finite covering over the punctured line is used only to
parametrize the ends. No algebraicity condition on the coefficients
of the model or variation enters the estimate.
-/

namespace ZilberPink.Coordinates.Variation
open Filter Set Energy.Hermitian EndCover SectorPlot HodgeMinors
open scoped Topology
noncomputable section
variable {A : ModelObj} {s : ℕ} (V : Variation A.M s)

theorem entire_end (hd : sdim (whole A.X) = 1) (g : ℂ → A.X)
    (hf : ∀ t ∈ finiteEnd 0 1, A.M.HolomorphicCurveAt g t)
    (hh : ∀ x, {t ∈ finiteEnd 0 1 | g t = x}.Finite) : V.EntireEnd g := by
  classical
  by_cases ha : ∃ x, V.highOrbitLoss x
  swap
  · refine ⟨0,fun _ => ⟨Set.univ,univ_mem,1,fun H _ E hE => ?_⟩⟩
    have he := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => ha ⟨i,(hE i hi).1⟩)
    rw [he]; simp
  let y := g (around 0 (1/2) 0)
  obtain ⟨x,hx⟩ := ha
  have hm := V.moving_rank_of_loss y hx
  let p := (V.monodromyOrbitRank y-2).toNat
  have hp : (↑(p+2) : ℤ) = V.monodromyOrbitRank y := by unfold p;omega
  have he : (Order.height (whole A.X)).toNat = 1 := by unfold sdim at hd;omega
  have hs : A.M.SmoothOfDim 1 := he ▸ A.smooth.2
  obtain ⟨D,H,Q,hD,hQ⟩ := V.holomorphicDisk_coherentLift hf (r:=1/2) (by norm_num)
    (by norm_num) (Path.refl (A.M.point y))
  obtain ⟨u,η,P,m,B,a,e,hA,hB⟩ := V.coherent_independent_sector hs hf
    (fun _ ht => frequent_of_finite hh ht) (by norm_num) (by norm_num) hp.le hD hQ
  let N := lieSpace (V.rational_algebraicMonodromy y)
  let X := (V.transportedFrame η).val
  let F := FlagGerm.family N V.weight V.label X P FlagGerm.slot p (V.transportedFrame η).property
  obtain ⟨R₀,T,d,hT⟩ := hD.strip_witness hp.symm η P
  obtain ⟨b,c,hc,hbc⟩ := value_regular hA ((hB 0).2.mono fun _ h => h.1)
  letI := neBot_tail 4 (by norm_num)
  obtain ⟨R,hR⟩ := (hB 4).2
  refine ⟨25*2^(FlagGerm.width s), fun k => ?_⟩
  let l := 1+k*d
  obtain ⟨L,T',ht⟩ := F.strip_count l (value B) (by norm_num : (0:ℝ) ≤ 4)
    hc hbc (fun Q h => (hB 4).1 Q h.frequently)
  obtain ⟨U,hU,hu⟩ := powerDisk_strip (r:=1/2) (by norm_num) D.pos (max R₀ (max R L))
  refine ⟨U,hU,max T T',?_⟩
  intro H hH E hE
  simp only [max_le_iff] at hH
  let f := g ∘ disk 0 (1/2) D.m
  have hw (x : A.X) : ∃ (t : ℂ) (w : Fin (FlagGerm.width s) → ℤ), x ∈ E →
      f t = x ∧ t ∈ sector 4 L ∧ (∀ j, ‖(w j:ℂ)‖ ≤ H^l) ∧
        Fin.append (fun j => (w j:ℂ)) (value B t) ∈ F.locus := by
    by_cases h : x ∈ E
    swap
    · exact ⟨0,0,fun hh => (h hh).elim⟩
    obtain ⟨hp,hj,v,hv,he⟩ := hE x h
    obtain ⟨t,hi,hr,he'⟩ := hu v hv
    simp only [max_le_iff] at hr
    have heq : f t = x := (congrArg g he').trans he
    obtain ⟨_,γ,S,hs,_,hd,hl,hf,hg⟩ := hR ⟨hi,hr.2.1⟩
    obtain ⟨w,h₁,h₂⟩ := hT k H hH.1 t ⟨hi,hr.1⟩ (f t) γ S hs
      (heq.symm ▸ hp) (heq.symm ▸ hj) hd hl hf
    refine ⟨t,w,fun _ => ⟨heq,⟨hi,hr.2.2⟩,h₁,?_⟩⟩
    rw [hg]; exact h₂
  choose z w hw using hw
  exact ht H hH.2 _ E z w (fun u hu v hv he =>
    (hw u hu).1.symm.trans ((congrArg f he).trans (hw v hv).1))
    (fun i hi => (hw i hi).2.1) (fun i hi => (hw i hi).2.2.1) (fun i hi => (hw i hi).2.2.2)

theorem entire_of_projection {F : Finset ℂ} (G : A.M.CurveProjection F) : V.EntireCount := by
  have hd : sdim (whole A.X) = 1 := by simp only [sdim,← G.smooth.eq_height,Nat.cast_one]
  exact V.entireCount_of_disks G (V.entire_end hd)

theorem subpower_cost (hd : sdim (whole A.X) ≤ 1) : V.SubpowerCount :=
  V.subpowerCount_of_surjective hd fun B =>
    (V.pullback B.regular).subpowerCount_of_entire ((V.pullback B.regular).entire_of_projection B.proj)

/-- Count distinct points with at least two units of Hodge orbit
loss certified by rational projectors of denominator at most n.
The certifying space may vary with the point. This estimate is
global, including on noncompact curves. -/
theorem count_certificates (hd : sdim (whole A.X) ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let S := {y | GradingProjector.Cert V y n (V.data.a (whole A.X)-2)}
      S.Finite ∧ (S.ncard:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := V.subpower_cost hd ε hε
  refine ⟨C,hC,fun n hn => ?_⟩
  simpa only [V.cert_iff_lossCost,Nat.cast_le] using h n (by exact_mod_cast hn)

open RationalAdvance

theorem count_loss (hd : sdim (whole A.X) ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {y | V.highOrbitLoss y ∧ (lieDenominator V (ZilberPink.point y):ℝ) ≤ H}
      S.Finite ∧ (S.ncard:ℝ) ≤ C*H^ε := by
  obtain ⟨C,hC,h⟩ := V.subpower_cost hd ε hε
  refine ⟨C,hC,fun H hH => ?_⟩
  intro S
  obtain ⟨hf,ht⟩ := h H hH
  have hs : S ⊆ {y | V.highOrbitLoss y ∧ (V.lossCost y:ℝ) ≤ H} :=
    fun _ hy => ⟨hy.1,(Nat.cast_le.mpr (V.lossCost_le_native hy.1)).trans hy.2⟩
  exact ⟨hf.subset hs,(Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans ht⟩

theorem count_intrinsic (hd : sdim (whole A.X) ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {y | V.highOrbitLoss y ∧ (V.intrinsicHeight (ZilberPink.point y):ℝ) ≤ H}
      S.Finite ∧ (S.ncard:ℝ) ≤ C*H^ε := by
  obtain ⟨C,hC⟩ := lieDenominator_le_intrinsicHeight V
  let n := 9*(s*s)+1
  let D : ℝ := C+1
  have hD : 1 ≤ D := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn : (0:ℝ) < n := by unfold n;positivity
  let η := ε/n
  obtain ⟨L,hL,h⟩ := V.count_loss hd η (div_pos hε hn)
  refine ⟨L*D^η,by positivity,fun H hH => ?_⟩
  intro S
  obtain ⟨hf,ht⟩ := h (D*H^n) (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH))
  have hs : S ⊆ {y | V.highOrbitLoss y ∧ (lieDenominator V (ZilberPink.point y):ℝ) ≤ D*H^n} := by
    rintro y ⟨hp,hb⟩
    have hy := hC (ZilberPink.point y)
    refine ⟨hp,?_⟩
    calc
      _ ≤ (C:ℝ)*(V.intrinsicHeight (ZilberPink.point y):ℝ)^(9*(s*s)) := by exact_mod_cast hy
      _ ≤ (C:ℝ)*H^(9*(s*s)) := by gcongr
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (pow_le_pow_right₀ hH (Nat.le_succ _)) (by positivity) (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by positivity),
    show (n:ℝ)*η = ε by unfold η;field_simp,←mul_assoc] at ht
  exact ⟨hf.subset hs,(Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans ht⟩

end
end ZilberPink.Coordinates.Variation
