import ZilberPink.Spectrum.Heat.Bounds
import ZilberPink.Spectrum.Products.Spaces

/-!
# Second moments from exponential bounds on the directed tests

Compare the residual second moment with the primitive of the
exponential envelope. Subdivision removes the quadratic error
over each interval of thresholds.
-/

namespace ZilberPink.Transport.Law
open Filter MeasureTheory Spectrum
open scoped Topology
noncomputable section
variable (P : Law) {a b C u s t : ℝ}

private theorem firstAbove_step (hs : 0 ≤ s) (hst : s ≤ t) :
    P.firstAbove s ≤ P.firstAbove t + (t-s) := by
  rw [firstAbove,firstAbove,← P.residual_integral_eq hs,← P.residual_integral_eq (hs.trans hst)]
  have he := integral_mono (P.residual_integrable hs)
    ((P.residual_integrable (hs.trans hst)).add (integrable_const (t-s))) fun x => by
      change max (|x|-s) 0 ≤ max (|x|-t) 0 + (t-s)
      exact max_le (by linarith only [le_max_left (|x|-t) 0])
        (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hst))
  simpa [integral_add (P.residual_integrable (hs.trans hst)) (integrable_const (t-s))] using he

theorem secondAbove_le_exp (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ t, 0 ≤ t → P.firstAbove t ≤ b * Real.exp (-t/a)) (hs : 0 ≤ s) :
    P.secondAbove s ≤ 2*a*b * Real.exp (-s/a) := by
  let f := fun t => P.secondAbove t/2 - a*b*Real.exp (-t/a)
  have hm : ∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t := by
    apply monotone_threshold
    intro s t hs hst
    have he : (a+(t-s))*b*Real.exp (-t/a) ≤ a*b*Real.exp (-s/a) := by
      rw [show -s/a = -t/a + (t-s)/a by ring,Real.exp_add]
      have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-s)/a)) ha.le
      rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_one,add_comm] at hl
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hb (Real.exp_pos (-t/a)).le)]
    have hh := (P.firstAbove_step hs hst).trans (add_le_add_left (h t (hs.trans hst)) (t-s))
    unfold f
    linarith only [he,(P.secondAbove_step hs hst).1,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hst)]
  have he : ∀ᶠ t : ℝ in atTop, f s ≤ P.secondAbove t/2 := by
    filter_upwards [eventually_ge_atTop s] with t ht
    exact (hm s t hs ht).trans (sub_le_self _ (by positivity))
  have hl := ge_of_tendsto (P.secondAbove_zero_limit.div_const 2) he
  unfold f at hl
  linarith only [hl]

theorem second_le_envelope (hc : 0 < C) (hu : 0 < u)
    (h : ∀ b t, 0 ≤ t → P.test b t ≤ u * Heat.envelope C (t/u)) :
    P.second ≤ 4*u^2*C^2*Real.exp C := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      P.firstAbove t ≤ (2*u*C*Real.exp C) * Real.exp (-t/(u*C)) := by
    have hl := add_le_add (h false t ht) (h true t ht)
    rw [Heat.envelope,show -C⁻¹*(t/u) = -t/(u*C) by ring] at hl
    unfold firstAbove
    linarith only [hl]
  have hh := P.secondAbove_le_exp (mul_pos hu hc) (by positivity) he (le_refl 0)
  rw [secondAbove_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at hh
  linarith only [hh]

end
end ZilberPink.Transport.Law

/-!
## Products of identified registers

If the two assignments are identities after numbering their
cloud words, pairing the numberings identifies the minimal
product. Alphabets multiply at each site, so the heat energies
add and sites with singleton alphabets remain singletons.
-/

namespace ZilberPink.Spectrum.Presentation.WireCatalogue
open Matrix
noncomputable section
variable (P : Data) (B C : WireCatalogue P.κ) {V W : Type} [Fintype V] [Fintype W]
    (A : System B.X V) (D : System C.X W)
local notation "T" => System.multiple A D Complement.Order.minimal
local notation "X" => Alphabet B.D A.μ
local notation "Y" => Alphabet C.D D.μ
local notation "Z" => Alphabet (WireCatalogue.D (B.mul C)) (System.μ T)

theorem alphabet_multiple (j : P.κ) :
    Fintype.card (Z j) = Fintype.card (X j) * Fintype.card (Y j) :=
  (Fintype.card_congr (B.permute P C A D j)).trans (Fintype.card_prod _ _)

theorem subsingleton_multiple (j : P.κ) (h₁ : Subsingleton (X j)) (h₂ : Subsingleton (Y j)) :
    Subsingleton (Z j) := by
  exact ⟨fun _ _ => (B.permute P C A D j).injective (Subsingleton.elim _ _)⟩

variable [DecidableEq V] [DecidableEq W] (hA : (B.data P).Identified A) (hD : (C.data P).Identified D)

def identified_multiple [DecidableEq (V × W)] : ((B.mul C).data P).Identified T where
  empty := by
    haveI := hA.empty
    haveI := hD.empty
    refine ⟨fun i => ?_⟩
    rcases h : A.joint D (.inl i) with ⟨v|v,w|w⟩
    · exact isEmptyElim v
    · exact isEmptyElim v
    · exact isEmptyElim w
    exact Sum.inl_ne_inr ((A.joint D).injective (h.trans (A.joint_out D v w).symm))
  index := ((Equiv.piCongrRight (B.permute P C A D)).trans
    (Equiv.arrowProdEquivProdArrow P.κ X Y)).trans (hA.index.prodCongr hD.index)
  output := by
    unfold Data.output
    rw [B.minimal_assignment]
    ext ⟨v,w⟩ x
    simp only [submatrix_apply,id_eq,System.joint_out]
    let a j := (B.permute P C A D j (x j)).1
    let d j := (B.permute P C A D j (x j)).2
    change (B.data P).output A v a * (C.data P).output D w d =
      (1 : Matrix (V × W) (V × W) ℂ) (v,w) (hA.index a,hD.index d)
    rw [hA.output,hD.output]
    simp only [submatrix_apply,id_eq,one_apply,Prod.ext_iff,ite_and,ite_mul,one_mul,zero_mul]
    split_ifs <;> rfl

include hA hD in
theorem energy_multiple [Nonempty V] [Nonempty W] :
    Heat.energy P.h Z = Heat.energy P.h X + Heat.energy P.h Y := by
  unfold Heat.energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  haveI : Nonempty (X j) := hA.inhabited j
  haveI : Nonempty (Y j) := hD.inhabited j
  rw [B.alphabet_multiple P C A D j,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add]

end
end ZilberPink.Spectrum.Presentation.WireCatalogue

/-!
## Heating a product of identity registers

At signal R, we estimate the gain at threshold t by applying the heat
bound at signal R*u and threshold t/u. This estimate of the relative law
works in any component containing both presentations.
-/

namespace ZilberPink.Spectrum.Presentation.Small
open Heat Filter Transport
noncomputable section
open Classical

variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
    (T : Small M) {R : ℝ} (hr : 0 < R) (A B : T.families hr)
local notation "P" => Scales.P (T.scale hr)
local notation "S" => T.shifted hr
local notation "x" => Calculus.point (T.calculus hr) A
local notation "y" => Calculus.point (T.calculus hr) B
local notation "q" => Asymptotic.mk (L : Filter α)

def Warm (u C : ℝ) : Prop :=
  ∀ᶠ i in (L : Filter α), ∃ o : (M.P i).κ, (M.P i).h o = 0 ∧
    (∀ j, j ≠ o → Subsingleton (Alphabet (P i).D (A.sys i).μ j)) ∧
    (Fintype.card (M.P i).κ : ℝ) ≤ C ∧ (∑ j, |(M.P i).h j|) + (M.P i).τ / 2 ≤ R*u ∧
    energy (M.P i).h (Alphabet (P i).D (B.sys i).μ) ≤ C*(R*u)^2

variable (a : ∀ i, ((T.scale hr).P i).Identified (A.sys i))
    (b : ∀ i, ((T.scale hr).P i).Identified (B.sys i))

include a in
private theorem identified_zero : A.value = 0 := by
  rw [Family.value, ← map_zero q]
  apply congrArg q
  funext i
  rw [Family.original, (a i).original_zero, zero_div, Pi.zero_apply]

include a b in
private theorem switched_call (k : Bool) (t : ℝ) :
    (if k then (S).call y x t else (S).call x y t) =
      q (fun i => (P i).original ((P i).switched (A.sys i) (B.sys i) k (R*t)) / (T.scale hr).s i) := by
  cases k
  · change (S).call x y t = _
    rw [Shifted.call_neg]
    change (A.join (B.shift (R*(-t)))).value - A.value = _
    rw [identified_zero T hr A a, sub_zero, mul_neg]
    rfl
  change (S).call y x t = _
  rw [Shifted.call_neg, Shifted.gain, sup_comm]
  change ((A.shift (R*(-t))).join B).value - B.value = _
  rw [identified_zero T hr B b, sub_zero, mul_neg]
  rfl

variable {u C : ℝ} (hu : 0 < u) (hc : 0 ≤ C) (h : T.Warm hr A B u C)

include a b hu hc h in
private theorem warm_call (k : Bool) (t : ℝ) (ht : 0 ≤ t) :
    (if k then (S).call y x t else (S).call x y t) ≤
      Asymptotic.const (L : Filter α) (u * envelope (2*C+1) (t/u)) := by
  rw [switched_call T hr A B a b]
  apply Asymptotic.mk_le_of_eventually_le
  filter_upwards [h] with i hi
  obtain ⟨o, ho, hD, hn, hy, hen⟩ := hi
  have hh := (a i).gain_bound (b i) o ho hD hc (mul_pos hr hu) hn hy hen k (div_nonneg ht hu.le)
  rw [show R*u*(t/u) = R*t by field_simp, ← mul_assoc, ← div_div, div_le_iff₀ hu] at hh
  exact hh.trans_eq (mul_comm _ _)

def heated_tails (h₁ : T.Warm hr A B 1 C) : (S).Tails x y where
  f := envelope (2*C+1)
  integrable := envelope_integrable (by positivity)
  vanishes := envelope_limit (by positivity)
  forward t ht := by
    simpa using warm_call T hr A B a b zero_lt_one hc h₁ false t ht
  reverse t ht := by
    simpa using warm_call T hr A B a b zero_lt_one hc h₁ true t ht

variable {O : (T.calculus hr).Space} (H : (T.shifted hr).Tails O ((T.calculus hr).point A))
    (K : (T.shifted hr).Tails O ((T.calculus hr).point B))

include a b hu hc h in
theorem warm_test (k : Bool) (t : ℝ) (ht : 0 ≤ t) :
    (((S).laws O).law H.point K.point).test k t ≤ u * envelope (2*C+1) (t/u) := by
  apply (Asymptotic.const_le (L : Filter α) _ _).mp
  have he : Asymptotic.const (L : Filter α) ((((S).laws O).law H.point K.point).test k t) =
      if k then (S).call y x t else (S).call x y t := by
    cases k
    · exact (H.call_eq K t).symm
    rw [((S).laws O).reverse]
    exact (K.call_eq H t).symm
  rw [he]
  exact warm_call T hr A B a b hu hc h k t ht

include a b hu hc h in
theorem warm_dist :
    dist H.point K.point ^ 2 ≤ 4*u^2*(2*C+1)^2*Real.exp (2*C+1) := by
  rw [← ((S).laws O).second]
  exact Law.second_le_envelope _ (by positivity) hu (T.warm_test hr A B a b hu hc h H K)

end
end ZilberPink.Spectrum.Presentation.Small
