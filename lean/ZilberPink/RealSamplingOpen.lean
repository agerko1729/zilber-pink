import ZilberPink.RealSamplingVariable

/-!
# Subpower samples in pieces closed at every positive slack
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {m : ℕ} {f : ℕ → Vec n → Vec m} {P : ℕ → Finset (JetRing m)}

def testsAt (f : Vec n → Vec m) (P : Finset (JetRing m)) (p : P) (y : Vec n) : ℝ :=
  (eval (f y) p.val).re

theorem continuous_testsAt {f : Vec n → Vec m} (hf : Continuous f) (P : Finset (JetRing m)) (p : P) :
    Continuous (testsAt f P p) := Complex.continuous_re.comp (p.val.continuous_eval.comp hf)

theorem Stable.slack (h : Stable L u S) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hf : PolynomialMap L u f) (hP : LowHeightList L u P) :
    Stable L u (fun a => {w | Slack (S a) (testsAt (f a) (P a)) w}) := by
  intro z hz N
  have hm := h.tail hu z (hz.mono fun _ h => h.mem) N
  have hs := slack_bounds hu z (hz.mono fun _ h => ⟨h.real,h.pos,Slack.upper h,h.size⟩) N
  filter_upwards [hz,hm,hs,hf.slack_test hu hP N] with a hz hm hs ht
  have hp (p : P a) := ht _ p.property hz.real (hz.tests p)
  filter_upwards [hm,hs,eventually_all.mpr hp] with w hm hs ht hw hr
  obtain ⟨_,hp,hu,hb⟩ := hs hw hr
  exact ⟨hr,hm hw hr,hp,hu,hb,fun i => ht i hw hr⟩

theorem Stable.sample_open (h : Stable L u S) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hf : PolynomialMap L u f) (hP : LowHeightList L u P)
    (hc : ∀ᶠ a in (L : Filter ℕ), ∀ c : ℝ, 0 < c → IsClosed {y ∈ S a | ∀ p ∈ P a, c ≤ (eval (f a y) p).re})
    (hn : ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ S a, star y = y ∧ ∀ p ∈ P a, 0 < (eval (f a y) p).re) :
    ∃ x : ℕ → Vec n, Small L u x ∧
      ∀ᶠ a in (L : Filter ℕ), x a ∈ S a ∧ star (x a) = x a ∧ ∀ p ∈ P a, 0 < (eval (f a (x a)) p).re := by
  let T := fun a => {w | Slack (S a) (testsAt (f a) (P a)) w}
  have hm : ∀ᶠ a in (L : Filter ℕ), ∃ y ∈ T a, star y = y ∧ LexMax (T a) y := by
    filter_upwards [hc,hn] with a hc hn
    obtain ⟨z,hz,hr,hp⟩ := hn
    let q := testsAt (f a) (P a)
    have hq := continuous_testsAt (hf.continuous a) (P a)
    have he (c : ℝ) (h : 0 < c) : IsClosed {x ∈ S a | ∀ i, c ≤ q i x} := by
      rw [show {x ∈ S a | ∀ i, c ≤ q i x} = {x ∈ S a | ∀ p ∈ P a, c ≤ (eval (f a x) p).re} by
        ext w
        exact and_congr_right fun _ => ⟨fun h p hp => h ⟨p,hp⟩, fun h p => h _ p.property⟩]
      exact hc c h
    obtain ⟨v,hv,hm⟩ := exists_slack_max (S a) q hq he (slack_nonempty (S a) q hr hz (fun p => hp _ p.property))
    exact ⟨v,hv,hv.real,hm⟩
  obtain ⟨y,hy,he⟩ := (h.slack hu hf hP).sample hu hm
  refine ⟨fun a => Fin.tail (y a),hy.select hu Fin.succ,?_⟩
  filter_upwards [he] with a he
  exact ⟨he.1.mem,congrArg Fin.tail he.2.1,fun p hp => he.1.pos.trans_le (he.1.tests ⟨p,hp⟩)⟩

end
end ZilberPink.Precision.RealSampling
