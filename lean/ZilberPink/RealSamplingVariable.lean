import ZilberPink.RealSamplingZero
import ZilberPink.RealSamplingSlack

/-!
# Bounds on the slack variable persist along real prime germs
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates MvPolynomial PrimeChart Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {S : ℕ → Set (Vec n)}
variable {m : ℕ} {f : ℕ → Vec n → Vec m} {z : ℕ → Vec (n+1)}

theorem PolynomialMap.augment (hf : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop) :
    PolynomialMap L u (fun a (y : Vec (n+1)) => Fin.cons (y 0) (f a (Fin.tail y))) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨_,lowHeight_X hu 0,fun _ _ => by simp⟩
  | succ i =>
    obtain ⟨p,hp,h⟩ := hf i
    exact ⟨_,hp.rename (Fin.succEmb n),fun a w => (h a (Fin.tail w)).trans (eval_rename ..).symm⟩

theorem Stable.tail (h : Stable L u S) (hu : Tendsto u (L : Filter ℕ) atTop) :
    Stable L u (fun a => Fin.tail ⁻¹' S a) := by
  intro z hz N
  obtain ⟨M⟩ := exists_maximalSystem hu (fun a => Fin.tail (z a))
  filter_upwards [h _ hz M,M.exact_projection_mem N (Fin.succEmb n) hu (.of_forall fun _ => rfl)] with a h he
  filter_upwards [continuous_tail.continuousAt.eventually h] with w h hw hr
  apply h _ (congrArg Fin.tail hr)
  intro p hp
  exact (eval_rename _ _ _).symm.trans (hw _ (he p hp))

theorem slack_bounds (hu : Tendsto u (L : Filter ℕ) atTop) :
    Stable L u (fun _ => {y : Vec (n+1) | star y = y ∧ 0 < (y 0).re ∧ (y 0).re ≤ 1 ∧
      ∀ i : Fin n, (y 0).re * (y i.succ).re ^ 2 ≤ 1}) := by
  let q : JetRing (n+1) := 1 - X 0
  let p : Fin n → JetRing (n+1) := fun i => 1 - X 0 * (X i.succ * X i.succ)
  have hh : LowHeight L u (fun _ => q) := (lowHeight_one hu).sub (lowHeight_X hu 0) hu
  have hp (i) : LowHeight L u (fun _ => p i) :=
    (lowHeight_one hu).sub ((lowHeight_X hu 0).mul ((lowHeight_X hu i.succ).mul (lowHeight_X hu i.succ) hu) hu) hu
  have he (y : Vec (n+1)) : 0 ≤ (eval y q).re ↔ (y 0).re ≤ 1 := by simp [q]
  have he' (y : Vec (n+1)) (hr : star y = y) (i : Fin n) :
      0 ≤ (eval y (p i)).re ↔ (y 0).re * (y i.succ).re ^ 2 ≤ 1 := by
    have hi (j) : (y j).im = 0 := by
      have hh := congrArg Complex.im (congrFun hr j)
      change -(y j).im = (y j).im at hh
      linarith
    simp [p,Complex.mul_re,hi,pow_two]
  intro z hz N
  have hf := polynomialMap_id (n:=n+1) hu
  filter_upwards [hz,hf.nonneg hu N hh,eventually_all.mpr (fun i => hf.nonneg hu N (hp i))] with a hz hh hp
  obtain ⟨hr,hl,hu,hs⟩ := hz
  have hc : Continuous (fun y : Vec (n+1) => (y 0).re) := Complex.continuous_re.comp (continuous_apply 0)
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hl),hh hr ((he _).mpr hu),
    eventually_all.mpr (fun i => hp i hr ((he' _ hr i).mpr (hs i)))] with y hl hh hp hy hr
  exact ⟨hr,hl,(he _).mp (hh hy hr),fun i => (he' _ hr i).mp (hp i hy hr)⟩

theorem PolynomialMap.slack_test (hf : PolynomialMap L u f) (hu : Tendsto u (L : Filter ℕ) atTop)
    {E : ℕ → Finset (JetRing m)} (hE : LowHeightList L u E) (N : MaximalSystem L u z) :
    ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ E a,
      star (z a) = z a → (z a 0).re ≤ (eval (f a (Fin.tail (z a))) p).re → ∀ᶠ w in 𝓝 (z a),
        w ∈ PrimeChart.locus (N.prime a) → star w = w → (w 0).re ≤ (eval (f a (Fin.tail w)) p).re := by
  apply hE.eventually_all
  intro p hp _
  let q := fun a => rename (Fin.succEmb m) (p a) - X 0
  have hq : LowHeight L u q := (hp.rename (Fin.succEmb m)).sub (lowHeight_X hu 0) hu
  have he (a) (w : Vec (n+1)) : 0 ≤ (eval (Fin.cons (w 0) (f a (Fin.tail w))) (q a)).re ↔
      (w 0).re ≤ (eval (f a (Fin.tail w)) (p a)).re := by
    simp only [q,map_sub,eval_rename,eval_X,Fin.cons_zero,Complex.sub_re,sub_nonneg]
    rfl
  filter_upwards [(hf.augment hu).nonneg hu N hq] with a ha hr hh
  filter_upwards [ha hr ((he a _).mpr hh)] with w h hw hr
  exact (he a w).mp (h hw hr)

end
end ZilberPink.Precision.RealSampling
