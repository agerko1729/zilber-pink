import ZilberPink.HorizontalJetHeight
import ZilberPink.LogarithmicJetScale

/-!
# Height witnesses at arithmetic points on optimal members

A witness need only contain the point and have orbit
dimension no larger than that of the optimum. The
logarithm of its intrinsic height is subpower in a
common chart budget for the point and the optimum.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r}

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {A : Set X} {Z : ℕ → Subvariety X}

def HasPointHeightWitnesses (V : Variation M r) (A : Set X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop,
    ∀ Y ∈ optima V.data.e (M.arithmeticInside A), M.chartCost Y ≤ k →
      ∀ x ∈ (Y : Set X), M.pointsOf (fun _ => x) 0 ∈ M.chartBounded k →
        ∃ W : Subvariety X, x ∈ (W : Set X) ∧ V.data.a W ≤ V.data.a Y ∧ V.intrinsicHeight W ≤ 2^(H k)

def ArithmeticPointHeightBound (V : Variation M r) (A : Set X) : Prop :=
  ∃ N : ℕ, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) → V.intrinsicHeight Z ≤ (2+M.chartCost Z)^N

private theorem power_bits (N : ℕ) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ k : ℕ in atTop, (2+k)^N ≤ 2^(H k) := by
  let H := fun k => bandBits k * (2*N)
  refine ⟨H,(subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have h : k ≤ 2^(bandBits k) :=
    (Nat.lt_pow_succ_log_self one_lt_two k).le.trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))
  calc
    _ ≤ (k^2)^N := Nat.pow_le_pow_left (by nlinarith) _
    _ = k^(2*N) := (pow_mul _ _ _).symm
    _ ≤ (2^(bandBits k))^(2*N) := Nat.pow_le_pow_left h _
    _ = _ := (pow_mul _ _ _).symm

theorem OptimalHeightBound.pointHeightWitnesses (h : V.OptimalHeightBound A) : V.HasPointHeightWitnesses A := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨H,hH,hh⟩ := power_bits N
  refine ⟨H,hH,?_⟩
  filter_upwards [hh] with k hh Y hY hk x hx _
  exact ⟨Y,hx,le_rfl,(hN Y hY).trans ((Nat.pow_le_pow_left (Nat.add_le_add_left hk _) _).trans hh)⟩

theorem ArithmeticPointHeightBound.pointHeightWitnesses (h : V.ArithmeticPointHeightBound A)
    (hM : M.StableOverAlgebraics) : V.HasPointHeightWitnesses A := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨H,hH,hh⟩ := power_bits N
  refine ⟨H,hH,?_⟩
  filter_upwards [hh] with k hh Y hY _ x hx hk
  let Z := M.pointsOf (fun _ => x) 0
  have hZ := hM.defined_of_chartBounded hk
  have hle := (M.chartCost_le_iff hZ k).mpr hk
  exact ⟨Z,mem_singleton _,V.domain_mono (show Z ≤ Y from singleton_subset_iff.mpr hx),
    (hN x (hY.1.1 hx) hZ).trans ((Nat.pow_le_pow_left (Nat.add_le_add_left hle _) _).trans hh)⟩

theorem HasPointHeightWitnesses.bounds (h : V.HasPointHeightWitnesses A)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : ∀ a, M.chartCost (Z a) ≤ u a) {N : ℕ} {w : ℕ → X}
    (hw : ∀ᶠ a in (I : Filter ℕ), w a ∈ (Z a : Set X) ∧ M.pointsOf w a ∈ M.chartBounded (u a ^ N)) :
    ∃ (W : ℕ → Subvariety X) (v : ℕ → ℕ), Subpower I v u ∧
      (∀ᶠ a in (I : Filter ℕ), w a ∈ (W a : Set X) ∧ V.data.a (W a) ≤ V.data.a (Z a)) ∧
      ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (W a) ≤ 2^(v a) := by
  classical
  obtain ⟨H,hH,h⟩ := h
  let k := fun a => u a ^ (N+1)
  have hk (a) : u a ≤ k a := by
    by_cases he : u a = 0
    · exact he.symm ▸ Nat.zero_le _
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.pos_of_ne_zero he) (show 1 ≤ N+1 by omega)
  have ht : Tendsto k (I : Filter ℕ) atTop := tendsto_atTop_mono hk hu
  have hb : Subpower I (H ∘ k) u := by
    intro j
    filter_upwards [ht.eventually (hH (j*(N+1)))] with a h
    change H (k a)^(j*(N+1)) ≤ u a^(N+1) at h
    rw [pow_mul] at h
    by_contra! hn
    exact h.not_gt (Nat.pow_lt_pow_left hn (by omega))
  let P := fun a (Y : Subvariety X) => w a ∈ (Y : Set X) ∧ V.data.a Y ≤ V.data.a (Z a) ∧
    V.intrinsicHeight Y ≤ 2^H (k a)
  have hp : ∀ᶠ a in (I : Filter ℕ), ∃ Y, P a Y := by
    filter_upwards [ht.eventually h,hw,hu.eventually (eventually_gt_atTop 0)] with a h hw hu
    exact h _ (hz a) ((hc a).trans (hk a)) _ hw.1
      (M.chartBounded_mono (Nat.pow_le_pow_right hu (Nat.le_succ N)) hw.2)
  let W := fun a => if h : ∃ Y, P a Y then h.choose else Z a
  have hW : ∀ᶠ a in (I : Filter ℕ), P a (W a) := hp.mono fun a h => by
    simpa only [W,dif_pos h] using h.choose_spec
  refine ⟨W,fun a => bandBits (u a) + H (k a),(subpower_bandBits hu).add hu hb,
    hW.mono fun _ h => ⟨h.1,h.2.1⟩,fun C => ?_⟩
  filter_upwards [hW,hu.eventually (eventually_ge_atTop C)] with a hW ha
  rw [pow_add]
  have he := (Nat.lt_pow_succ_log_self one_lt_two (u a)).le
  exact Nat.mul_le_mul ((ha.trans he).trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))) hW.2.2

end
end ZilberPink.Coordinates.Variation
