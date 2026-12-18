import ZilberPink.DetectorOrbitBound
import ZilberPink.RationalNormalizer
import ZilberPink.RationalProducts

/-!
# Tangents to products of group arcs

Translate the derivative back to the identity by multiplying
on the right by the inverse of the central value. For a
product, the second translated derivative is conjugated by
the first central value. It stays in the specified subspace
if this central value normalizes it.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Filter Set
open scoped Topology

variable {r : ℕ} {R : Submodule ℂ (Mat r)} {f g : ℂ → Mat r} {X Y : Mat r}

private theorem product_deriv
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (Y i j) 0) (i j : Fin r) :
    HasDerivAt (fun t => (f t * g t) i j) ((X * g 0 + f 0 * Y) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).fun_mul (hg k j)

private theorem product_const_deriv (B : Mat r)
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0) (i j : Fin r) :
    HasDerivAt (fun t => (f t * B) i j) ((X * B) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hf i k).mul_const _

private theorem product_const_analytic (B : Mat r)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => f t i j) 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => (f t * B) i j) 0 := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hf i k).fun_mul analyticAt_const

private def TangentIn (R : Submodule ℂ (Mat r)) (f : ℂ → Mat r) : Prop :=
  ∃ X ∈ R, ∀ i j, HasDerivAt (fun t => f t i j) ((X * f 0) i j) 0

private theorem tangentIn_of_mem {G : Set (Mat r)} (hG : RationalGroup G) (hR : lieSpace hG ≤ R)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => f t i j) 0) (hm : ∀ᶠ t in 𝓝 0, f t ∈ G) : TangentIn R f := by
  let X : Mat r := fun i j => deriv (fun t => f t i j) 0
  have hd (i j) : HasDerivAt (fun t => f t i j) (X i j) 0 := (hf i j).differentiableAt.hasDerivAt
  have h₀ := hm.self_of_nhds
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne h₀)
  have ht : X * (f 0)⁻¹ ∈ lie G :=
    ⟨fun t => f t * (f 0)⁻¹, Matrix.mul_nonsing_inv _ hu,
      hm.mono fun _ h => hG.mul_mem _ h _ (hG.inv_mem h₀),
      fun i j => ⟨product_const_analytic _ hf i j, (product_const_deriv _ hd i j).deriv⟩⟩
  refine ⟨_, hR ht, ?_⟩
  rw [mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]
  exact hd

private theorem TangentIn.mul (hf : TangentIn R f) (hg : TangentIn R g)
    (hn : f 0 ∈ normalizer R) : TangentIn R (fun t => f t * g t) := by
  obtain ⟨X, hX, hf⟩ := hf
  obtain ⟨Y, hY, hg⟩ := hg
  refine ⟨_, R.add_mem hX (hn.2 Y hY), fun i j => ?_⟩
  have he : (X + f 0 * Y * (f 0)⁻¹) * (f 0 * g 0) = X * f 0 * g 0 + f 0 * (Y * g 0) := by
    simp only [add_mul, mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn.1)]
  rw [he]
  exact product_deriv hf hg i j

private theorem tangentIn_product {n : ℕ} (F : Fin n → ℂ → Mat r)
    (hf : ∀ i, TangentIn R (F i)) (hn : ∀ i, F i 0 ∈ normalizer R) :
    TangentIn R (fun t => (List.ofFn (fun i => F i t)).prod) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    refine ⟨0, R.zero_mem, fun i j => ?_⟩
    rw [zero_mul]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun i => F i.succ) (fun i => hf i.succ) (fun i => hn i.succ)) (hn 0)

/-- It suffices for a single product to admit holomorphic lifts
of arcs at one invertible point in the generated group. -/
theorem lie_groupClosure_le_of_lift {ι : Type*} {G : ι → Set (Mat r)}
    (hg : ∀ i, RationalGroup (G i)) (hn : ∀ i, G i ⊆ normalizer R) (hl : ∀ i, lieSpace (hg i) ≤ R)
    (l : List ι) (B : Mat r) (hB : B ∈ groupClosure G)
    (h : ∀ (f : ℂ → Mat r), f 0 = B → (∀ i j, AnalyticAt ℂ (fun z => f z i j) 0) →
      (∀ᶠ z in 𝓝 0, f z ∈ groupClosure G) → ∃ F : Fin l.length → ℂ → Mat r,
        (∀ i s t, AnalyticAt ℂ (fun z => F i z s t) 0) ∧
        ∀ᶠ z in 𝓝 0, (∀ i, F i z ∈ G (l.get i)) ∧ (List.ofFn (fun i => F i z)).prod = f z) :
    lieSpace (rational_generated hg) ≤ R := by
  rintro X ⟨f, h₀, hm, hf⟩
  have hd (i j) : HasDerivAt (fun t => f t i j) (X i j) 0 := by
    rw [← (hf i j).2]
    exact (hf i j).1.differentiableAt.hasDerivAt
  let g := fun t => f t * B
  have hg₀ : g 0 = B := by simp only [g, h₀, one_mul]
  obtain ⟨F, hF, he⟩ := h g hg₀ (product_const_analytic B (fun i j => (hf i j).1))
    (hm.mono fun _ h => (rational_generated hg).mul_mem _ h _ hB)
  have hlim (i) : ∀ᶠ z in 𝓝 0, F i z ∈ G (l.get i) := he.mono fun _ h => h.1 i
  have ht (i) := tangentIn_of_mem (hg (l.get i)) (hl (l.get i)) (hF i) (hlim i)
  obtain ⟨Y, hY, hder⟩ := tangentIn_product F ht (fun i => hn _ (hlim i).self_of_nhds)
  have hval : (List.ofFn (fun i => F i 0)).prod = B := he.self_of_nhds.2.trans hg₀
  have hmul : X * B = Y * B := by
    ext i j
    have h' : (fun z => g z i j) =ᶠ[𝓝 0] (fun z => (List.ofFn (fun i => F i z)).prod i j) :=
      he.mono fun _ h => congrFun (congrFun h.2.symm i) j
    have hD := (hder i j).congr_of_eventuallyEq h'
    simp only [hval] at hD
    exact (product_const_deriv B hd i j).unique hD
  have heq : X = Y := by
    have he := congrArg (fun T => T * B⁻¹) hmul
    simpa only [mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.1), mul_one] using he
  rwa [heq]

end ZilberPink.Coordinates.MatrixWords
