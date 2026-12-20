import ZilberPink.BKUDetectorPoints

/-!
# From low chart budgets to a uniform polynomial detector bound

For one nonprincipal ultrafilter it suffices to have the estimate
up to the scale itself whenever the chart budgets are subpower.
A failed polynomial bound would contradict this estimate at
the scale given by growing powers of the budgets.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

variable {r m k : ℕ} {G : Set (Mat r)} {H K : ℝ}

theorem Short.mono (h : Short G m k H) (hk : H ≤ K) : Short G m k K := by
  intro v hi hf
  apply Submodule.span_mono (show small G m k H ⊆ small G m k K from ?_) (h v hi hf)
  exact fun _ hu => ⟨hu.1,hu.2.1,fun i => (hu.2.2 i).trans hk⟩

theorem HasShortDetector.mono (h : HasShortDetector G m k H) (hk : H ≤ K) :
    HasShortDetector G m k K := by
  obtain ⟨D,hm,hd,hs⟩ := h
  exact ⟨D,hm,hd,hs.mono hk⟩

end ZilberPink.Coordinates.Tensor.BKUDetector

namespace ZilberPink.Coordinates.Variation

open Filter Precision Tensor.BKUDetector
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X} {z : X} {m k : ℕ}

def ShortAt (V : Variation M r) (z : X) (m k : ℕ) (x : X) (H : ℝ) : Prop :=
  ∃ t : V.GenericMark z (M.pointsOf (fun _ => x) 0), HasShortDetector t.group m k H

def LowShortDetectors (V : Variation M r) (A : Set X) (z : X) (m k : ℕ) (I : Ultrafilter ℕ) : Prop :=
  ∀ (u b : ℕ → ℕ) (x : ℕ → X), Tendsto u (I : Filter ℕ) atTop → Subpower I b u →
    (∀ i, x i ∈ A ∧ M.pointsOf (fun _ => x i) 0 ∈ M.chartBounded (b i)) →
    ∀ᶠ i in (I : Filter ℕ), V.ShortAt z m k (x i) (u i)

theorem LowShortDetectors.polynomial {I : Ultrafilter ℕ} (h : V.LowShortDetectors A z m k I)
    (hi : (I : Filter ℕ) ≤ atTop) :
    ∃ N : ℕ, ∀ (b : ℕ) (x : X), x ∈ A → M.pointsOf (fun _ => x) 0 ∈ M.chartBounded b →
      V.ShortAt z m k x ((2+(b:ℝ))^N) := by
  classical
  by_contra! bad
  choose b x hx hc he using bad
  let u := fun i : ℕ => (2+b i)^i
  have hu : Tendsto u (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ 2+b i) i))
      (tendsto_id.mono_left hi)
  have hb : Subpower I b u := by
    intro j
    filter_upwards [(eventually_ge_atTop j).filter_mono hi] with i hij
    exact (Nat.pow_le_pow_left (by omega : b i ≤ 2+b i) j).trans (Nat.pow_le_pow_right (by omega) hij)
  obtain ⟨i,ht⟩ := (h u b x hu hb (fun i => ⟨hx i,hc i⟩)).exists
  apply he i
  simpa only [u,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] using ht

theorem ShortPointBits.of_polynomial {N : ℕ}
    (h : ∀ (b : ℕ) (x : X), x ∈ A → M.pointsOf (fun _ => x) 0 ∈ M.chartBounded b →
      V.ShortAt z m k x ((2+(b:ℝ))^N)) :
    V.ShortPointBits A := by
  refine ⟨z,m,k,fun b => bandBits b * (2*N),
    (subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := h b x hx hZ
  refine ⟨t,ht.mono ?_⟩
  have he : (2+b)^N ≤ (2:ℕ)^(bandBits b*(2*N)) := by
    refine (Nat.pow_le_pow_left (show 2+b ≤ b^2 by nlinarith only [hb]) _).trans ?_
    rw [← pow_mul]
    exact Legendre.IsogenyHeight.bits_power _ _
  exact_mod_cast he

theorem LowShortDetectors.bits {I : Ultrafilter ℕ} (h : V.LowShortDetectors A z m k I)
    (hi : (I : Filter ℕ) ≤ atTop) : V.ShortPointBits A := by
  obtain ⟨_,ht⟩ := h.polynomial hi
  exact ShortPointBits.of_polynomial ht

end
end ZilberPink.Coordinates.Variation
