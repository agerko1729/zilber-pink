import ZilberPink.YWField
import ZilberPink.YDLiftedPath

/-!
# Variation of a relaxed scalar log norm along an open path
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric.Grid

open Set MeasureTheory

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {M : FlatMetric X ρ} {P : Finset ℂ} (A : M.Grid P)
    {s t : ℝ} {γ : ℝ → Ω} {U : Set ℂ}

theorem log_walk (f : LogField X ρ) {e : ℝ} (B : PathDisks s t) (hγ : ContinuousOn γ (Icc s t))
    (hd : ∀ x ∈ Icc s t, B.D x = diskAt P (X.z (γ x)))
    (hu : ∀ x ∈ Icc s t, (B.D x).region ⊆ U) (hs : U ⊆ X.base)
    (hi : f.Bounded U e) {v : Vec r} (hv : v ≠ 0) :
    |f.mean (A.lift (γ s)) v - f.mean (A.lift (γ t)) v| ≤
      256 * (3 * B.cost t + 1) * Real.sqrt e := by
  obtain ⟨C⟩ := B.exists_lifted X.cover le_rfl B.le le_rfl hγ
    (fun x hx => by rw [hd x hx]; rfl) (fun x hx => (hu x hx).trans hs)
  let q := fun i => f.mean (C.chart i) v
  have hm (i : ℕ) : q i = f.mean (A.lift (γ (C.time i))) v :=
    f.same _ _ (hd _ (C.mem i)) ((C.center i).trans (A.center _).symm) v
  have hb (i : ℕ) (hk : i ≤ C.last) :
      |q 0 - q i| ≤ 256 * i * Real.sqrt e := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : |q i - q (i + 1)| ≤ 256 * Real.sqrt e :=
        f.next _ _ hi (hu _ (C.mem i)) (hu _ (C.mem (i + 1))) (C.next i (by omega)) (C.overlap i (by omega)) hv
      have ht := abs_sub_le (q 0) (q i) (q (i + 1))
      rw [Nat.cast_succ]
      linarith only [ht, h, ih (by omega)]
  have ht := hb C.last le_rfl
  rw [hm 0, hm C.last, C.start, C.finish] at ht
  refine ht.trans ?_
  gcongr
  linarith only [C.count]

end ZilberPink.Energy.Hermitian.FlatMetric.Grid
