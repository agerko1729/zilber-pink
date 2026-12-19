import ZilberPink.FaceGrowthClasses
import ZilberPink.ComparableEndsPositive

/-!
# Finiteness without a height ratio restriction for common face weights

All the height parameters need only exceed the fixed lower bound.
The positive integral combination may depend on the vector.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Filter Set Matrix WeightDescent NormedSpace WeightEstimate
open scoped Topology

variable {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
    {D : Chains (generator N (index 1))} (hW : CommonWeights N D)

include h hn hF hW

theorem finite_common (hw : w = 2*p) (hk : 0 < k) (R K : ℝ) :
    ∃ (B ε C : ℝ) (S : Finset (Vec r)), 0 < ε ∧ ∀ (z : Vec k) (y : Vec d),
      (∀ i, B ≤ (z i).im) → (∀ i, |(z i).re| ≤ R) → ‖y‖ < ε → ∀ v, Integral v →
        v ∈ step a (H (z,y)) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ (∃ c : Vec k, ‖c‖ ≤ C ∧ (generator N (z-c)).mulVec v = 0) ∧
        ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (generator N (index m)).mulVec v = 0 := by
  classical
  by_contra hf
  let S (n : ℕ) := (MetricCompact.finite_integral_norm_le (I := Fin r) n).toFinset
  have hh (n : ℕ) : ∃ (t : ℝ) (z : Vec k) (y : Vec d) (v : Vec r),
      Box z (n+1) t R ∧ ‖y‖ < 1/((n:ℝ)+1) ∧
      Integral v ∧ v ∈ step a (H (z,y)) p ∧ (pairing Q v v).re ≤ K ∧
      ¬ (v ∈ S n ∧ ∃ c : Vec k, ‖c‖ ≤ n ∧ (generator N (z-c)).mulVec v = 0) := by
    by_contra hg
    refine hf ⟨n+1,1/((n:ℝ)+1),n,S n,by positivity,?_⟩
    intro z y hz hr hy v hv hp hK
    have hi : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (z i).im) hi
    have hs : Box z (n+1) (z i).im R := ⟨hz,fun j => hi j (Finset.mem_univ _),⟨i,rfl⟩,hr⟩
    have he : v ∈ S n ∧ ∃ c : Vec k, ‖c‖ ≤ n ∧ (generator N (z-c)).mulVec v = 0 :=
      Classical.byContradiction fun hb => hg ⟨_,z,y,v,hs,hy,hv,hp,hK,hb⟩
    obtain ⟨hs,c,hc,he⟩ := he
    refine ⟨hs,⟨c,hc,he⟩,?_⟩
    have hu (j : Fin k) : 0 < ((z-c) j).im := by
      rw [Pi.sub_apply,Complex.sub_im,sub_pos]
      exact (Complex.im_le_norm _).trans_lt ((norm_le_pi_norm _ _).trans_lt (hc.trans_lt ((lt_add_one _).trans_le (hz j))))
    exact exists_positive_index (hn.rational_kernel hv) he hu
  choose t z y v hz hy hv hp hK hb using hh
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) (L:Filter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left hL
  have hy' : Tendsto y (L:Filter ℕ) (𝓝 0) := squeeze_zero_norm' (Eventually.of_forall fun i => (hy i).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hL)
  have hS : BoxApproach (L:Filter ℕ) z y t (fun n => (n:ℝ)+1) R :=
    ⟨tendsto_atTop_mono (fun n => (lt_add_one _).le) ht,hy',Eventually.of_forall hz⟩
  obtain ⟨u,s,c,hu,hc,_,he⟩ := h.common_stable hn hF hW hw hS (Eventually.of_forall hv) (Eventually.of_forall hp) (Eventually.of_forall hK)
  obtain ⟨i,⟨he,ha⟩,hi,hc⟩ := (he.and ((ht.eventually (eventually_ge_atTop (max ‖u‖ (‖s‖+1)))).and
    (hc.norm.eventually (gt_mem_nhds (lt_add_one _))))).exists
  apply hb i
  rw [he]
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi
  exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨hu,h₁⟩,c i,hc.le.trans h₂,ha⟩

end ZilberPink.Coordinates.JointCusp.Pencils
