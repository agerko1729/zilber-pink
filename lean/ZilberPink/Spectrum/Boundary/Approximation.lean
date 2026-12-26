import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import ZilberPink.Spectrum.Extension

/-!
# Approximating continuous functions on a semiring spectrum

The normalized differences of logarithms form an additive group.
Its uniform closure contains the real multiples of each logarithm
and is a lattice, since sums of high powers approximate maxima.

This is the approximation used in §A5 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {S : Type*} [CommSemiring S] {R : S → S → Prop}

private theorem eval_pos {a : S} (ha : R 1 a) (f : spectrum R) : 0 < f.val a := by
  obtain ⟨g,hg,he⟩ := f.property
  rw [← he]
  exact zero_lt_one.trans_le (by simpa using hg 1 a ha)

private def coord (a : S) (ha : R 1 a) : C(spectrum R,ℝ) :=
  ⟨fun f => Real.log (f.val a),
    ((continuous_apply a).comp continuous_subtype_val).log (fun f => (eval_pos ha f).ne')⟩

variable (h : Bounded R)

include h in
private theorem above_pow {a : S} (ha : R 1 a) (m : ℕ) : R 1 (a^m) := by
  simpa only [one_pow] using h.pow ha m

include h in
private theorem above_mul {a b : S} (ha : R 1 a) (hb : R 1 b) : R 1 (a*b) := by
  simpa only [one_mul] using h.mul₂ ha hb

private theorem eval_pow (f : spectrum R) (a : S) (m : ℕ) : f.val (a^m) = (f.val a)^m := by
  obtain ⟨g,_,he⟩ := f.property
  rw [← he,map_pow]

private theorem log_product (f : spectrum R) {a b : S} (ha : R 1 a) (hb : R 1 b) (m n : ℕ) :
    Real.log (f.val (a^m * b^n)) = m * Real.log (f.val a) + n * Real.log (f.val b) := by
  have he : f.val (a^m * b^n) = f.val (a^m) * f.val (b^n) := by
    obtain ⟨g,_,he⟩ := f.property
    rw [← he,map_mul]
  rw [he,eval_pow,eval_pow,Real.log_mul (pow_ne_zero _ (eval_pos ha f).ne')
    (pow_ne_zero _ (eval_pos hb f).ne'),Real.log_pow,Real.log_pow]

private def logs : AddSubgroup C(spectrum R,ℝ) where
  carrier := {v | ∃ a b : S, ∃ n : ℕ, R 1 a ∧ R 1 b ∧ 0 < n ∧
    ∀ f, (n:ℝ)*v f = Real.log (f.val a) - Real.log (f.val b)}
  zero_mem' := ⟨1,1,1,h.refl 1,h.refl 1,Nat.zero_lt_one,fun _ => by simp⟩
  neg_mem' := by
    rintro v ⟨a,b,n,ha,hb,hn,he⟩
    exact ⟨b,a,n,hb,ha,hn,fun f => by rw [ContinuousMap.neg_apply,mul_neg,he,neg_sub]⟩
  add_mem' := by
    rintro v w ⟨a,b,n,ha,hb,hn,he⟩ ⟨c,d,m,hc,hd,hm,hf⟩
    refine ⟨a^m*c^n,b^m*d^n,n*m,above_mul h (above_pow h ha m) (above_pow h hc n),
      above_mul h (above_pow h hb m) (above_pow h hd n),Nat.mul_pos hn hm,fun f => ?_⟩
    rw [ContinuousMap.add_apply,Nat.cast_mul,log_product f ha hc,log_product f hb hd]
    linear_combination (m:ℝ)*he f + (n:ℝ)*hf f

private theorem coord_mem (a : S) (ha : R 1 a) : coord a ha ∈ logs h := by
  refine ⟨a,1,1,ha,h.refl _,Nat.zero_lt_one,fun f => ?_⟩
  obtain ⟨g,_,he⟩ := f.property
  change (1:ℕ) * Real.log (f.val a) = _
  simp [← he]

private theorem smul_log {v : C(spectrum R,ℝ)} (hv : v ∈ logs h) (c : ℝ) :
    c • v ∈ (logs h).topologicalClosure := by
  refine Rat.denseRange_cast.induction_on c
    ((logs h).isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const)) fun r => ?_
  apply (logs h).le_topologicalClosure
  rw [Rat.cast_def,div_eq_mul_inv,mul_smul,Int.cast_smul_eq_zsmul]
  apply (logs h).zsmul_mem
  obtain ⟨a,b,n,ha,hb,hn,he⟩ := hv
  refine ⟨a,b,n*r.den,ha,hb,Nat.mul_pos hn r.den_pos,fun f => ?_⟩
  rw [ContinuousMap.smul_apply,smul_eq_mul,Nat.cast_mul,mul_assoc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr r.den_nz),he]

private theorem log_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    max (Real.log x) (Real.log y) ≤ Real.log (x+y) ∧
    Real.log (x+y) ≤ max (Real.log x) (Real.log y) + Real.log 2 := by
  refine ⟨max_le (Real.log_le_log hx (le_add_of_nonneg_right hy.le))
    (Real.log_le_log hy (le_add_of_nonneg_left hx.le)),?_⟩
  have h : x+y ≤ max x y * 2 := by rw [mul_two]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (Real.log_le_log (add_pos hx hy) h).trans ?_
  rw [Real.log_mul (hx.trans_le (le_max_left _ _)).ne' two_ne_zero]
  rcases le_total x y with he | he
  · rw [max_eq_right he,max_eq_right (Real.log_le_log hx he)]
  rw [max_eq_left he,max_eq_left (Real.log_le_log hy he)]

private theorem positive_part {v : C(spectrum R,ℝ)} (hv : v ∈ logs h) :
    v ⊔ 0 ∈ (logs h).topologicalClosure := by
  letI : CompactSpace (spectrum R) := isCompact_iff_compactSpace.mp h.compact_spectrum
  obtain ⟨a,b,n,ha,hb,hn,he⟩ := hv
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hne : 0 < (n:ℝ)*ε := mul_pos (Nat.cast_pos.mpr hn) hε
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.log 2 / ((n:ℝ)*ε))
  have hm₀ : 0 < m := Nat.cast_pos.mp ((div_pos (Real.log_pos one_lt_two) hne).trans hm)
  let N := m*n
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm₀ hn)
  have herr : Real.log 2 < (N:ℝ)*ε := by
    simpa only [N,Nat.cast_mul,mul_assoc] using (div_lt_iff₀ hne).mp hm
  have hA := above_pow h ha m
  have hB := above_pow h hb m
  have hC := h.trans hA (h.add_right (a^m) (b^m))
  let z := (N:ℝ)⁻¹ • (coord _ hC - coord _ hB)
  have hz (f) : (N:ℝ)*z f = Real.log (f.val (a^m+b^m)) - Real.log (f.val (b^m)) :=
    mul_inv_cancel_left₀ hN.ne' _
  refine ⟨z,⟨_,_,N,hC,hB,Nat.mul_pos hm₀ hn,hz⟩,(ContinuousMap.dist_lt_iff hε).mpr fun f => ?_⟩
  have hh : f.val (a^m+b^m) = f.val (a^m) + f.val (b^m) := by
    obtain ⟨g,_,hg⟩ := f.property
    rw [← hg,map_add]
  have ht : (N:ℝ)*max (v f) 0 =
      max (Real.log (f.val (a^m))) (Real.log (f.val (b^m))) - Real.log (f.val (b^m)) := by
    rw [← max_sub_sub_right,sub_self,mul_max_of_nonneg _ _ hN.le,mul_zero,eval_pow,eval_pow,
      Real.log_pow,Real.log_pow,← mul_sub,← he,Nat.cast_mul,mul_assoc]
  obtain ⟨hl,hu⟩ := log_sum (eval_pos hA f) (eval_pos hB f)
  rw [← hh] at hl hu
  have hle : max (v f) 0 ≤ z f := by
    apply le_of_mul_le_mul_left _ hN
    rw [ht,hz]
    exact sub_le_sub_right hl _
  change |max (v f) 0 - z f| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
  apply lt_of_mul_lt_mul_left _ hN.le
  rw [mul_sub,hz,ht]
  linarith only [herr,hu]

private theorem separates : ((logs h).topologicalClosure : Set C(spectrum R,ℝ)).SeparatesPointsStrongly := by
  let L := (logs h).topologicalClosure
  have hconst (b : ℝ) : ContinuousMap.const (spectrum R) b ∈ L := by
    have h₂ : R 1 2 := by simpa using h.nat (by decide : 1 ≤ 2)
    have he : ContinuousMap.const (spectrum R) b = (b / Real.log 2) • coord 2 h₂ := by
      ext f
      obtain ⟨g,_,hg⟩ := f.property
      change b = b / Real.log 2 * Real.log (f.val 2)
      rw [← hg,map_ofNat,div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
    rw [he]
    exact smul_log h (coord_mem h _ _) _
  intro u f g
  by_cases he : f = g
  · subst g; exact ⟨_,hconst (u f),rfl,rfl⟩
  obtain ⟨a,ha⟩ : ∃ a, f.val a ≠ g.val a := not_forall.mp (fun hv => he (Subtype.ext (funext hv)))
  have hn : a ≠ 0 := by
    rintro rfl
    obtain ⟨_,_,hf⟩ := f.property
    obtain ⟨_,_,hg⟩ := g.property
    simp [← hf,← hg] at ha
  let v := coord a (h.one hn)
  have hv : v f ≠ v g := fun hh => ha (Real.log_injOn_pos (eval_pos (h.one hn) f) (eval_pos (h.one hn) g) hh)
  let t := (u f - u g) / (v f - v g)
  have ht : t * (v f - v g) = u f - u g := div_mul_cancel₀ _ (sub_ne_zero.mpr hv)
  refine ⟨t • v + ContinuousMap.const _ (u g - t * v g),
    L.add_mem (smul_log h (coord_mem h _ _) t) (hconst _),?_,?_⟩
  · change t * v f + (u g - t * v g) = u f
    linarith only [ht]
  exact add_sub_cancel _ _

private theorem dense_logs : closure (logs h : Set C(spectrum R,ℝ)) = Set.univ := by
  letI : CompactSpace (spectrum R) := isCompact_iff_compactSpace.mp h.compact_spectrum
  let L := (logs h).topologicalClosure
  have hc : IsClosed (L : Set C(spectrum R,ℝ)) := (logs h).isClosed_topologicalClosure
  have hp (v : C(spectrum R,ℝ)) (hv : v ∈ L) : v ⊔ 0 ∈ L := by
    let t : C(ℝ,ℝ) := ⟨fun x => max x 0,continuous_id.max continuous_const⟩
    exact closure_minimal (fun _ hw => positive_part h hw) (hc.preimage (ContinuousMap.continuous_postcomp t)) hv
  have hs (v : C(spectrum R,ℝ)) (hv : v ∈ L) (w : C(spectrum R,ℝ)) (hw : w ∈ L) : v ⊔ w ∈ L := by
    have he : v ⊔ w = ((v - w) ⊔ 0) + w := by
      ext f
      change max (v f) (w f) = max (v f - w f) 0 + w f
      rw [← sub_self (w f),max_sub_sub_right,sub_add_cancel]
    rw [he]
    exact L.add_mem (hp _ (L.sub_mem hv hw)) hw
  have hi (v : C(spectrum R,ℝ)) (hv : v ∈ L) (w : C(spectrum R,ℝ)) (hw : w ∈ L) : v ⊓ w ∈ L := by
    have he : v ⊓ w = -((-v) ⊔ (-w)) := by
      ext f
      change min (v f) (w f) = -max (-v f) (-w f)
      rw [max_neg_neg,neg_neg]
    rw [he]
    exact L.neg_mem (hs _ (L.neg_mem hv) _ (L.neg_mem hw))
  have he := ContinuousMap.sublattice_closure_eq_top (L : Set C(spectrum R,ℝ))
    ⟨0,L.zero_mem⟩ hi hs (separates h)
  rwa [hc.closure_eq] at he

include h in
/-- Continuous functions on the spectrum are uniformly approximable
by normalized differences of two logarithmic evaluations. -/
theorem Bounded.log_approx (u : spectrum R → ℝ) (hu : Continuous u) (ε : ℝ) (he : 0 < ε) :
    ∃ a b : S, ∃ n : ℕ, R 1 a ∧ R 1 b ∧ 0 < n ∧ ∀ f : spectrum R,
      |(Real.log (f.val a) - Real.log (f.val b)) / (n:ℝ) - u f| < ε := by
  letI : CompactSpace (spectrum R) := isCompact_iff_compactSpace.mp h.compact_spectrum
  let U : C(spectrum R,ℝ) := ⟨u,hu⟩
  have hm : U ∈ closure (logs h : Set C(spectrum R,ℝ)) := by rw [dense_logs]; exact Set.mem_univ _
  obtain ⟨v,⟨a,b,n,ha,hb,hn,hv⟩,hd⟩ := Metric.mem_closure_iff.mp hm ε he
  refine ⟨a,b,n,ha,hb,hn,fun f => ?_⟩
  rw [← hv,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'),abs_sub_comm]
  exact (ContinuousMap.dist_lt_iff he).mp hd f

end
end ZilberPink.Spectrum
