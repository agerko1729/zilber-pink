import ZilberPink.CMUnitInvariant
import ZilberPink.CMFrobApprox

/-!
# Frobenius comparison for the normalized level-one invariant
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {X : Type} {l : Filter X} [l.NeBot] {q f : X → ℂ} {p : ℕ}

theorem numerator_frob (hp : p.Prime) (ho : Odd p)
    (ht : Tendsto q l (𝓝 0)) (hn : ∀ᶠ z in l, q z ≠ 0)
    (he : Expansion l q f) (hf : Tendsto f l (𝓝 0)) (hfn : ∀ᶠ z in l, f z ≠ 0) :
    Frob l q p (fun z => numerator (f z)) (fun z => numerator (f z ^ p)) := by
  let g := fun z => f z ^ p
  have hg : Tendsto g l (𝓝 0) := by simpa [g,zero_pow hp.ne_zero] using hf.pow p
  have hgn : ∀ᶠ z in l, g z ≠ 0 := hfn.mono fun z hz => pow_ne_zero _ hz
  have hh : Frob l q p f g := Frob.self he p
  have h₁ := unit_frob ht hn hp ho hh hf hg hfn hgn
  have hneg : Frob l q p (fun z => -f z) (fun z => -g z) := by
    simpa only [ho.neg_pow] using Frob.self he.neg p
  have h₂ := unit_frob ht hn hp ho hneg (by simpa using hf.neg) (by simpa using hg.neg)
    (hfn.mono fun _ h => neg_ne_zero.mpr h) (hgn.mono fun _ h => neg_ne_zero.mpr h)
  have hpow (k : ℕ) (hk : k ≠ 0) := unit_frob ht hn hp ho (hh.pow k)
    (by simpa [zero_pow hk] using hf.pow k) (by simpa [zero_pow hk] using hg.pow k)
    (hfn.mono fun _ h => pow_ne_zero k h) (hgn.mono fun _ h => pow_ne_zero k h)
  have hi := (hpow 2 (by decide)).inv hp.ne_zero
    (unit_limit (by simpa using hf.pow 2)) (unit_limit (by simpa using hg.pow 2))
  have hc : Frob l q p (fun _ => 4096) (fun _ => 4096) := Frob.nat hp 4096
  exact ((h₁.mul h₂).sub (((hc.mul (hh.pow 3)).mul (hpow 4 (by decide))).mul (h₁.sub h₂ hp ho)) hp ho).mul
    (hi.pow 2)

end Delta
end
end ZilberPink.Legendre
