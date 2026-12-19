import ZilberPink.RealSamplingOpen
import ZilberPink.RealSamplingComponent

/-!
# Samples in individual connected components of basic real semialgebraic sets
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {m : ℕ} {f : ℕ → Vec n → Vec m} {E G P : ℕ → Finset (JetRing m)}

def piece (f : Vec n → Vec m) (E G P : Finset (JetRing m)) : Set (Vec n) :=
  {w | star w = w ∧ (∀ p ∈ E, eval (f w) p = 0) ∧
    (∀ p ∈ G, 0 ≤ (eval (f w) p).re) ∧ ∀ p ∈ P, 0 < (eval (f w) p).re}

private theorem closed_level {f : Vec n → Vec m} (hf : Continuous f) (E G P : Finset (JetRing m))
    (c : ℝ) (hc : 0 < c) : IsClosed (piece f E G P ∩ {w | ∀ p ∈ P, c ≤ (eval (f w) p).re}) := by
  let B := fun (Q : Finset (JetRing m)) (c : ℝ) => {w | ∀ p ∈ Q, c ≤ (eval (f w) p).re}
  have hh (Q : Finset (JetRing m)) (c : ℝ) : IsClosed (B Q c) := by
    simp only [B,Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const (Complex.continuous_re.comp (p.continuous_eval.comp hf))
  have he : IsClosed {w | ∀ p ∈ E, eval (f w) p = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (p.continuous_eval.comp hf) continuous_const
  have ht : piece f E G P ∩ B P c =
      {w : Vec n | star w = w} ∩ {w | ∀ p ∈ E, eval (f w) p = 0} ∩ B G 0 ∩ B P c := by
    ext w
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.1⟩,h.1.2.2.1⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.1,h.1.1.2,h.1.2,fun p hp => hc.trans_le (h.2 p hp)⟩,h.2⟩⟩
  change IsClosed (piece f E G P ∩ B P c)
  rw [ht]
  exact (((isClosed_eq continuous_star continuous_id).inter he).inter (hh G 0)).inter (hh P c)

theorem stable_piece (hu : Tendsto u (L : Filter ℕ) atTop) (hf : PolynomialMap L u f)
    (hE : LowHeightList L u E) (hG : LowHeightList L u G) :
    Stable L u (fun a => piece (f a) (E a) (G a) (P a)) := by
  intro z hz N
  have he : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ E a, eval (f a (z a)) p = 0 → ∀ᶠ w in 𝓝 (z a),
      w ∈ PrimeChart.locus (N.prime a) → eval (f a w) p = 0 :=
    hE.eventually_all (fun _ hp _ => hf.zero hu N hp)
  have hg : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ G a, star (z a) = z a → 0 ≤ (eval (f a (z a)) p).re → ∀ᶠ w in 𝓝 (z a),
      w ∈ PrimeChart.locus (N.prime a) → star w = w → 0 ≤ (eval (f a w) p).re :=
    hG.eventually_all (fun _ hp _ => hf.nonneg hu N hp)
  filter_upwards [hz,he,hg] with a hz he hg
  have hp (p : JetRing m) (hp : p ∈ P a) : ∀ᶠ w in 𝓝 (z a), 0 < (eval (f a w) p).re :=
    (Complex.continuous_re.comp (p.continuous_eval.comp (hf.continuous a))).continuousAt.eventually
      (eventually_gt_nhds (hz.2.2.2 p hp))
  filter_upwards [(eventually_all_finset _).mpr (fun p h => he p h (hz.2.1 p h)),
    (eventually_all_finset _).mpr (fun p h => hg p h hz.1 (hz.2.2.1 p h)),(eventually_all_finset _).mpr hp] with w he hg hp hw hr
  exact ⟨hr,fun p h => he p h hw,fun p h => hg p h hw hr,hp⟩

theorem exists_component_sample (hu : Tendsto u (L : Filter ℕ) atTop) (hf : PolynomialMap L u f)
    (hE : LowHeightList L u E) (hG : LowHeightList L u G) (hP : LowHeightList L u P)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ piece (f a) (E a) (G a) (P a)) :
    ∃ y, Small L u y ∧ ∀ᶠ a in (L : Filter ℕ), y a ∈ connectedComponentIn (piece (f a) (E a) (G a) (P a)) (x a) := by
  let S := fun a => piece (f a) (E a) (G a) (P a)
  let C := fun a => connectedComponentIn (S a) (x a)
  have hh : Stable L u S := stable_piece hu hf hE hG
  have hc : Stable L u C := hh.component hu (.of_forall fun _ _ h => h.1) x
  have he : ∀ᶠ a in (L : Filter ℕ), ∀ c : ℝ, 0 < c → IsClosed {y ∈ C a | ∀ p ∈ P a, c ≤ (eval (f a y) p).re} := by
    filter_upwards [hx] with a ha c hc
    exact closed_component_inter ha (closed_level (hf.continuous a) _ _ _ c hc)
  obtain ⟨y,hy,hz⟩ := hc.sample_open hu hf hP he (hx.mono fun a h => ⟨x a,mem_connectedComponentIn h,h.1,h.2.2.2⟩)
  exact ⟨y,hy,hz.mono fun _ h => h.1⟩

end
end ZilberPink.Precision.RealSampling
