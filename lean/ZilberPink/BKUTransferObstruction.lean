import ZilberPink.BKUTransferVariation
import ZilberPink.BKUMatchDeform

/-!
# The symmetry obstruction for an arc of one-sided filtered maps
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open DiskFlow
variable {U : ℂ → Mat r} {W : ℂ → Mat n} {x y : ℂ} {i : Fin n} {j : Fin r}

variable {a : Fin r → ℤ} {b : Fin n → ℤ} {L : ℂ → Retract.Rect n r} {f : ℂ × ℂ → ℂ}
variable (ha : Regular P A) (hb : Regular Q B) (hc : ∀ z ∉ P, AnalyticAt ℂ A z)
    (hx : x ∉ P) (hy : y ∉ Q)
    (hu : AnalyticAt ℂ U x) (hw : AnalyticAt ℂ W y)
    (hU : ∀ᶠ t in 𝓝 x, Fundamental A U t) (hW : ∀ᶠ t in 𝓝 y, Fundamental B W t)

include ha hb hc hx hy hu hw hU hW in
/-- The implicit equation has a unique solution through the
given mark. This identifies the central slice with the original
germ, where the reverse map was known to preserve the flags. -/
theorem transfer_obstruction (hB : AnalyticAt ℂ B y) {M : Retract.Rect n r} {R : Retract.Rect r n} {u : ℂ → ℂ}
    (hij : b i < a j) (hM : (M*R)*(M*R) = M*R)
    (hu₀ : ContinuousAt u 0) (hu₁ : u 0 = x)
    (hh : ∀ᶠ t in 𝓝 0, Respects a b (frame U W (u t) (y+t) M) ∧ Respects b a (frame W U (y+t) (u t) R))
    (hp : (frame U W x y M * A x) i j ≠ 0) (hn : (B y * frame U W x y M) i j ≠ 0)
    (hD : frame W W y y (M*R) * B y * frame W W y y (M*R) ∉ parabolicSpace b 1)
    {v : ℂ → (Index r n → ℂ)}
    (hv : AnalyticAt ℂ v 0) (h₀ : v 0 = state x y (frame U W x y M))
    (hs : ∀ᶠ t in 𝓝 0, v t ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (states P Q A B a b i j)) ∧
      v t (.inl 0) = x + t ∧ v t (.inl 1) = y) :
    ∃ S : Mat n, frame W W y y ((M*R)*S*(M*R)) ∉ parabolicSpace b 1 ∧
      ∀ᶠ t in 𝓝 y, ∃ c : ℂ, frame W W t t (M*R) * (frame W W t t S - c • B t) * frame W W t t (M*R) ∈
        parabolicSpace b 1 := by
  let T := fun s => matrix (v s)
  let L := fun s => (W y)⁻¹ * T s * U (x+s)
  have ht : AnalyticAt ℂ T 0 := analytic_matrix fun k l => analyticAt_pi_iff.mp hv (.inr (k,l))
  have hL : AnalyticAt ℂ L 0 :=
    analytic_mul (analytic_mul analyticAt_const ht) (hu.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x))
  have hu' := isUnit_iff_ne_zero.mpr hU.self_of_nhds.1
  have hw' := isUnit_iff_ne_zero.mpr hW.self_of_nhds.1
  have ht₀ : T 0 = frame U W x y M := by dsimp only [T];rw [h₀];rfl
  have hm : L 0 = M := by
    simp only [L,ht₀,add_zero,frame,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu',
      Matrix.mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ hw']
  have hg : ∀ᶠ s in 𝓝 0, frame U W (x+s) y (L s) = T s := by
    have h' : Tendsto (fun s : ℂ => x+s) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using ((hasDerivAt_id' 0).const_add x).continuousAt.tendsto
    filter_upwards [h'.eventually hU] with s h
    simp only [frame,L,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1),
      Matrix.mul_one,Matrix.mul_nonsing_inv_cancel_left _ _ hw']
  have he : frame U W x y (L 0) = frame U W x y M := by simpa only [add_zero,ht₀] using hg.self_of_nhds
  obtain ⟨g,hg',he',h₁,hk,hr,hun⟩ := deform ha hb hc hx hy hu hw hU hW hL (he.symm ▸ hp) (a:=a) (b:=b) (by
    filter_upwards [hg,hs] with s heq hh
    rw [heq,←hh.2.1,←hh.2.2,show T s = matrix (v s) from rfl,state_matrix]
    exact hh.1)
  have hu' : u =ᶠ[𝓝 0] (fun t => g (0,t)) := hun u hu₀ hu₁ (by rw [hm];exact hh.mono fun _ h => h.1 i j hij)
  have hJ : ∀ᶠ t in 𝓝 0, Respects b a (frame W U (y+t) (g (0,t)) R) := by
    filter_upwards [hu',hh] with t ht hh'
    rw [←ht]
    exact hh'.2
  have he'' : tracked U W L y g (0,0) = frame U W x y M := by simp only [tracked,he',add_zero,he]
  exact supported_infinitesimal hU hW hij hL hg' he' h₁ hk R (M*R) (by rw [hm]) hM hJ hD (he''.symm ▸ hn) hB hr

end
end ZilberPink.CurveMatch
