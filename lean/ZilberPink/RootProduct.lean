import ZilberPink.FiniteProjection
import ZilberPink.ImplicitRoot
import ZilberPink.LocalChart

/-!
# Products over a moving selection of simple roots

Persistence and local confinement of the selection imply that
the implicit branches through the central roots parametrize
the selected roots bijectively near the given parameter.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {d : ℕ}

noncomputable def rootProduct (L : Vec d → Finset ℂ) (u : Vec (d + 1)) : ℂ :=
  ∏ z ∈ L (Fin.tail u), (u 0 - z)

theorem analyticAt_rootProduct {L : Vec d → Finset ℂ} {f : Polynomial (Pol d)} {u : Vec (d + 1)}
    (hr : ∀ t z, z ∈ L t → f.eval₂ (MvPolynomial.eval t) z = 0)
    (hs : ∀ z ∈ L (Fin.tail u), f.derivative.eval₂ (MvPolynomial.eval (Fin.tail u)) z ≠ 0)
    (hl : ∀ z ∈ L (Fin.tail u), ∀ U ∈ 𝓝 z, ∀ᶠ t in 𝓝 (Fin.tail u), ∃ w ∈ L t, w ∈ U)
    (hu : ∀ U : Set ℂ, IsOpen U → (↑(L (Fin.tail u)) : Set ℂ) ⊆ U →
      ∀ᶠ t in 𝓝 (Fin.tail u), (↑(L t) : Set ℂ) ⊆ U) :
    AnalyticAt ℂ (rootProduct L) u := by
  classical
  let x := Fin.tail u
  let I := ↥(L x)
  have hbranch (i : I) : ∃ (g : Vec d → ℂ) (W : Set ℂ), AnalyticAt ℂ g x ∧ g x = i.val ∧
      IsOpen W ∧ i.val ∈ W ∧ ∀ᶠ t in 𝓝 x, g t ∈ L t ∧ ∀ w ∈ L t, w ∈ W → w = g t := by
    obtain ⟨g, ha, hg, he⟩ := exists_analytic_root_of_coefficients MvPolynomial.eval f
      (fun j => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (f.coeff j))
      (hr x i i.property) (hs i i.property)
    obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp he
    obtain ⟨W, hW, ho, hi⟩ := mem_nhds_iff.mp hU
    refine ⟨g, W, ha, hg, ho, hi, ?_⟩
    filter_upwards [hV, hl i i.property W (ho.mem_nhds hi)] with t ht hw
    have huniq (w : ℂ) (hwt : w ∈ L t) (hwW : w ∈ W) : w = g t :=
      (hsub (show (w, t) ∈ U ×ˢ V from ⟨hW hwW, ht⟩)).mp (hr t w hwt)
    obtain ⟨w, hw, hwW⟩ := hw
    exact ⟨huniq w hw hwW ▸ hw, huniq⟩
  choose g W ha hg ho hi he using hbranch
  have hsub : (↑(L x) : Set ℂ) ⊆ ⋃ i, W i := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hi ⟨z, hz⟩⟩
  have hinj : ∀ᶠ t in 𝓝 x, Function.Injective (fun i => g i t) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ _ => h)
    have hn : g i x - g j x ≠ 0 := by
      rw [hg, hg]
      exact sub_ne_zero.mpr (fun e => h (Subtype.ext e))
    filter_upwards [((ha i).continuousAt.sub (ha j).continuousAt).eventually_ne hn] with t ht heq
    exact (ht (sub_eq_zero.mpr heq)).elim
  have hprod : ∀ᶠ t in 𝓝 x, ∀ y : ℂ, (∏ z ∈ L t, (y - z)) = ∏ i : I, (y - g i t) := by
    filter_upwards [eventually_all.mpr he, hu _ (isOpen_iUnion ho) hsub, hinj] with t ht ht' hj y
    have him : L t = Finset.univ.image (fun i => g i t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi'⟩ := mem_iUnion.mp (ht' hz)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ((ht i).2 z hz hi').symm⟩
      · intro hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact (ht i).1
    rw [him, Finset.prod_image hj.injOn]
  have hF : AnalyticAt ℂ (fun v : Vec (d + 1) => ∏ i : I, (v 0 - g i (Fin.tail v))) u :=
    Finset.analyticAt_fun_prod _ fun i _ =>
      (analyticAt_pi_iff.mp analyticAt_id 0).sub ((ha i).comp_of_eq (analyticAt_tail u) rfl)
  apply hF.congr
  filter_upwards [(analyticAt_tail u).continuousAt.eventually hprod] with v hv
  exact (hv (v 0)).symm

end ZilberPink.PrimeChart
