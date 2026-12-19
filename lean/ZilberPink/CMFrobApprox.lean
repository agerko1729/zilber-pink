import ZilberPink.CMUnit
import ZilberPink.CMFrobArithmetic

/-!
# Passing a cusp congruence through the discriminant product
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

def trunc (n : ℕ) (z : ℂ) : ℂ := (∏ i ∈ Finset.range n, (1 - z^(i+1)))^24

variable {X : Type} {l : Filter X} {q f g : X → ℂ} {p : ℕ}

theorem trunc_frob (hp : p.Prime) (ho : Odd p) (h : Frob l q p f g) (n : ℕ) :
    Frob l q p (trunc n ∘ f) (trunc n ∘ g) :=
  (Frob.prod (fun i => Frob.one.sub (h.pow (i+1)) hp ho) (Finset.range n)).pow 24

theorem trunc_limit (ht : Tendsto f l (𝓝 0)) (n : ℕ) : Tendsto (trunc n ∘ f) l (𝓝 1) := by
  have hc : Continuous (trunc n) := by unfold trunc; fun_prop
  have h := (hc.tendsto 0).comp ht
  have he : trunc n 0 = 1 := by simp [trunc]
  rwa [he] at h

theorem unit_trunc [l.NeBot] (ht : Tendsto f l (𝓝 0)) (hne : ∀ᶠ z in l, f z ≠ 0)
    (he : Expansion l q f) (n : ℕ) :
    Tendsto (fun z => (unit (f z) - trunc n (f z)) / q z ^ n) l (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := (he.next ht).coeff
  have h := ((unit_asymptotic n).comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hne⟩)).mul (hc.pow n)
  rw [zero_mul] at h
  refine h.congr' (hne.mono fun z hz => ?_)
  change (unit (f z) - trunc n (f z)) / f z ^ n * ((f z - 0) / q z)^n = _
  rw [sub_zero,div_pow,div_mul_div_cancel₀ (pow_ne_zero n hz)]

private theorem pow_difference (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1)) (n : ℕ)
    (hv : Tendsto (fun z => (f z - g z) / q z ^ n) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun z => (f z ^ k - g z ^ k) / q z ^ n) l (𝓝 0) := by
  induction k with
  | zero => simp only [pow_zero,sub_self,zero_div]; exact tendsto_const_nhds
  | succ k ih =>
    have hi := (ih.mul hf).add ((hg.pow k).mul hv)
    simp only [zero_mul,mul_zero,add_zero] at hi
    exact hi.congr' (.of_forall fun z => by ring)

theorem unit_frob [l.NeBot] (ht : Tendsto q l (𝓝 0)) (hn : ∀ᶠ z in l, q z ≠ 0)
    (hp : p.Prime) (ho : Odd p) (h : Frob l q p f g)
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) (hfn : ∀ᶠ z in l, f z ≠ 0)
    (hgn : ∀ᶠ z in l, g z ≠ 0) : Frob l q p (unit ∘ f) (unit ∘ g) := by
  refine ⟨unit_series hf hfn hn h.left,unit_series hg hgn hn h.right,Expansion.of_approx ht hn fun n => ?_⟩
  refine ⟨_,(trunc_frob hp ho h n).err,?_⟩
  have hu := pow_difference (unit_limit hf) (trunc_limit hf n) n (unit_trunc hf hfn h.left n) p
  have hv := (hu.sub (unit_trunc hg hgn h.right n)).div_const (p : ℂ)
  simp only [sub_self,zero_div] at hv
  refine hv.congr' (.of_forall fun z => ?_)
  dsimp only [Function.comp_apply,error]
  ring

end Delta
end
end ZilberPink.Legendre
