import ZilberPink.CMHeckePaired
import ZilberPink.CMUnitInvariant

/-!
# Transport of the discriminant product and normalized j-series
-/

namespace ZilberPink.Legendre.Delta

open Filter CM
open scoped Topology
noncomputable section

private def U (n : ℕ) (z : ℂ) : ℂ := (∏ i ∈ Finset.range n, (1-z^(i+1)))^24

variable {q f g : ℂ → ℂ} {σ : ℂ ≃+* ℂ}

private theorem unit_approx {c : ℂ} (ht : Tendsto f cusp (𝓝 0)) (hn : ∀ z, f z ≠ 0)
    (hc : Tendsto (tail q f 0) cusp (𝓝 c)) (n : ℕ) :
    Tendsto (fun z => (unit (f z)-U n (f z)) / q z^n) cusp (𝓝 0) := by
  have he := ((unit_asymptotic n).comp (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hn⟩)).mul (hc.pow n)
  rw [zero_mul] at he
  refine he.congr' (.of_forall fun z => ?_)
  change (unit (f z)-U n (f z)) / f z ^ n * ((f z-0)/q z)^n = _
  rw [sub_zero,div_pow,div_mul_div_cancel₀ (pow_ne_zero n (hn z))]

theorem paired_unit (ht : Tendsto q cusp (𝓝 0)) (hne : ∀ z, q z ≠ 0) (h : Paired q σ f g)
    (hf : Tendsto f cusp (𝓝 0)) (hg : Tendsto g cusp (𝓝 0)) (hfn : ∀ z, f z ≠ 0)
    (hgn : ∀ z, g z ≠ 0) : Paired q σ (unit ∘ f) (unit ∘ g) := by
  obtain ⟨c,hc,hd⟩ := (h.next hf).coeff
  rw [map_zero] at hd
  intro n
  have he : Paired q σ (U n ∘ f) (U n ∘ g) :=
    (Paired.prod (fun i => Paired.one.sub (h.pow (i+1))) (Finset.range n)).pow 24
  have hv := (PairedJet.vanishing (σ := σ) ht hne (unit_approx hf hfn hc n) (unit_approx hg hgn hd n)).lower
  simpa only [Function.comp_def,sub_add_cancel] using hv.add (he n)

theorem paired_numerator (ht : Tendsto q cusp (𝓝 0)) (hne : ∀ z, q z ≠ 0) (h : Paired q σ f g)
    (hf : Tendsto f cusp (𝓝 0)) (hg : Tendsto g cusp (𝓝 0)) (hfn : ∀ z, f z ≠ 0)
    (hgn : ∀ z, g z ≠ 0) : Paired q σ (numerator ∘ f) (numerator ∘ g) := by
  have hu := paired_unit ht hne h hf hg hfn hgn
  have hv := paired_unit ht hne h.neg (by simpa using hf.neg) (by simpa using hg.neg)
    (fun z => neg_ne_zero.mpr (hfn z)) (fun z => neg_ne_zero.mpr (hgn z))
  have hw (n : ℕ) (hn : n ≠ 0) := paired_unit ht hne (h.pow n)
    (by simpa [zero_pow hn] using hf.pow n) (by simpa [zero_pow hn] using hg.pow n)
    (fun z => pow_ne_zero n (hfn z)) (fun z => pow_ne_zero n (hgn z))
  have hi := (hw 2 (by decide)).inv (unit_limit (by simpa using hf.pow 2)) (unit_limit (by simpa using hg.pow 2))
  have hc : Paired q σ (fun _ => 4096) (fun _ => 4096) := by
    simpa only [map_ofNat] using Paired.const (q := q) (σ := σ) 4096
  exact ((hu.mul hv).sub (((hc.mul (h.pow 3)).mul (hw 4 (by decide))).mul (hu.sub hv))).mul (hi.pow 2)

theorem numerator_neg (u : ℂ) : numerator (-u) = numerator u := by
  simp only [numerator,neg_neg,neg_sq,show (-u)^3=-u^3 by ring,show (-u)^4=u^4 by ring]
  ring

end
end ZilberPink.Legendre.Delta
