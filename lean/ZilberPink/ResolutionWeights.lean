import ZilberPink.ResolutionPowers

/-!
# Choosing a common monomial scale for analytic coefficients of positive weights
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {F : Ultrafilter (Vec d)} (hF : (F : Filter (Vec d)) ≤ 𝓝 0)

include hF in
theorem Resolves.weights (h : Resolves d) {ι : Type} [Finite ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (f : ι → Vec d → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (hn : ∃ i, ∃ᶠ x in 𝓝 0, f i x ≠ 0) {b : Vec d → ℂ}
    (hb : AnalyticAt ℂ b 0) (hb' : ∃ᶠ x in 𝓝 0, b x ≠ 0) :
    ∃ (C : Chart d F 0) (a : Ex d) (g : ι → Vec d → ℂ), Normal (b ∘ C.g) ∧
      (∀ i, AnalyticAt ℂ (g i) 0) ∧ (∃ i, g i 0 ≠ 0) ∧
      (∀ i, (∀ᶠ x in 𝓝 0, f i x = 0) → g i = 0) ∧
      ∀ i, ∀ᶠ x in 𝓝 0, f i (C.g x) = mon a x ^ w i * g i x := by
  classical
  let J := {i : ι // ∃ᶠ x in 𝓝 0, f i x ≠ 0}
  obtain ⟨j,hj⟩ := hn
  letI : Nonempty J := ⟨⟨j,hj⟩⟩
  letI := Fintype.ofFinite J
  let N := ∏ i : J, w i.val
  have hN : 0 < N := Finset.prod_pos fun i _ => hw i.val
  let k (i : J) := ∏ j ∈ Finset.univ.erase i, w j.val
  have hk (i : J) : w i.val * k i = N := Finset.mul_prod_erase _ (fun j : J => w j.val) (Finset.mem_univ i)
  let c : Option (J ⊕ (J × J)) → Vec d → ℂ :=
    fun i => i.elim b (Sum.elim (fun i => f i.val) (fun p x => f p.1.val x ^ k p.1 - f p.2.val x ^ k p.2))
  have hc (i) : AnalyticAt ℂ (c i) 0 := by
    rcases i with _|i|⟨i,j⟩
    · exact hb
    · exact hf _
    exact ((hf _).fun_pow _).fun_sub ((hf _).fun_pow _)
  obtain ⟨D,hD,hD'⟩ := h.many hF c hc
  let q := fun i : J => f i.val ∘ D.g
  have hq (i) : Normal (q i) := hD' (some (.inl i)) i.property
  have hq' (i j) : Simple (fun x => q i x ^ k i - q j x ^ k j) := hD (some (.inr (i,j)))
  obtain ⟨a,G,hG,⟨j,hj⟩,he⟩ := weighted_divide (fun i : J => w i.val) k hN hk hq hq'
  let C := D.power hN
  let g (i) := if hi : ∃ᶠ x in 𝓝 0, f i x ≠ 0 then G ⟨i,hi⟩ else 0
  have hg (i : J) : g i.val = G i := dif_pos i.property
  refine ⟨C,a,g,(hD' none hb').power_input hN,?_,⟨j.val,by rwa [hg]⟩,?_,?_⟩
  · intro i
    unfold g
    split
    · exact hG _
    exact analyticAt_const
  · intro i hi
    exact dif_neg (not_frequently.mpr (hi.mono fun _ h => not_ne_iff.mpr h))
  intro i
  by_cases hi : ∃ᶠ x in 𝓝 0, f i x ≠ 0
  · rw [show g i = G ⟨i,hi⟩ from dif_pos hi]
    exact he ⟨i,hi⟩
  rw [show g i = 0 from dif_neg hi]
  push Not at hi
  simpa only [Pi.zero_apply,mul_zero] using C.lim.eventually hi

end
end ZilberPink.ComplexGerms.Resolution
