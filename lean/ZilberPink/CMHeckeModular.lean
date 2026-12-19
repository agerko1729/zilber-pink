import ZilberPink.CMHeckeSheets

/-!
# Galois comparison for modular functions with corresponding cusp expansions

Subtract matching principal parts in the normalized generator J.
A modular function with finite limit at the cusp is constant.
-/

namespace ZilberPink.Legendre.CM

open Delta Filter
open scoped Topology
noncomputable section

variable {N n : ℕ} {f g : ℂ → ℂ} {σ : ℂ ≃+* ℂ}

private theorem orders_of_limit (hN : 0 < N) (h : Modular f) {a : ℂ}
    (ht : Tendsto (cleared (Q N) n f) cusp (𝓝 a)) (ha : a ≠ 0) : 2*N ∣ n := by
  have hs : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using im_cusp)
  have he : (fun z => Q N 1 ^ n * cleared (Q N) n f z) =ᶠ[cusp]
      cleared (Q N) n f ∘ (fun z => z+1) := by
    filter_upwards [cusp_pos] with z hz
    simp only [Function.comp_apply,cleared,Q_shift,mul_pow,h.shift z hz,mul_assoc]
  have hh := tendsto_nhds_unique ((ht.const_mul (Q N 1 ^ n)).congr' he) (ht.comp hs)
  apply (Q_root hN).dvd_of_pow_eq_one
  exact mul_right_cancel₀ ha (hh.trans (one_mul a).symm)

private theorem lower (h : Paired (Q N) σ (cleared (Q N) (n+1) f) (cleared (Q N) (n+1) g))
    (ht : Tendsto (cleared (Q N) (n+1) f) cusp (𝓝 0)) :
    Paired (Q N) σ (cleared (Q N) n f) (cleared (Q N) n g) := by
  apply (h.next ht).congr' <;> refine .of_forall fun z => ?_ <;>
    simp only [tail,cleared,map_zero,sub_zero,pow_succ',mul_assoc,mul_div_cancel_left₀ _ (Q_ne _ _)]

theorem PairedLaurent.modular_value (h : PairedLaurent N σ f g) (hN : 0 < N)
    (hf : Modular f) (hg : Modular g) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (he : σ (J z) = J w) : σ (f z) = g w := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f g with
  | zero =>
    obtain ⟨c,hc,hd⟩ := hn.coeff
    have ht (F : ℂ → ℂ) : cleared (Q N) 0 F = F := by ext; simp [cleared]
    rw [ht] at hc hd
    rw [hf.constant hc z hz,hg.constant hd w hw]
  | succ n ih =>
    obtain ⟨c,hc,_⟩ := hn.coeff
    by_cases h₀ : c = 0
    · subst c
      exact ih hf hg (lower hn hc)
    obtain ⟨k,hk⟩ := orders_of_limit hN hf hc h₀
    let F := fun z => f z-c*J z^k
    let G := fun z => g z-σ c*J z^k
    have ha := hn.sub ((Paired.const c).mul ((paired_J σ hN).pow k))
    have hh (v : ℂ → ℂ) (a : ℂ) :
        (fun z => cleared (Q N) (n+1) v z - a*cleared (Q N) (2*N) J z ^ k) =ᶠ[cusp]
          cleared (Q N) (n+1) (fun z => v z-a*J z^k) := by
      exact .of_forall fun z => by simp only [cleared,hk,pow_mul,mul_pow]; ring
    have hb : Paired (Q N) σ (cleared (Q N) (n+1) F) (cleared (Q N) (n+1) G) :=
      ha.congr' (hh f c) (hh g (σ c))
    have ht := hc.sub ((((generator hN).leading.limit).pow k).const_mul c)
    rw [one_pow,mul_one,sub_self] at ht
    have hl := lower hb (ht.congr' (hh f c))
    have hu := ih (hf.subtractPower modular_J c k) (hg.subtractPower modular_J (σ c) k) hl
    rw [map_sub,map_mul,map_pow,he] at hu
    exact sub_left_inj.mp hu

end
end ZilberPink.Legendre.CM
