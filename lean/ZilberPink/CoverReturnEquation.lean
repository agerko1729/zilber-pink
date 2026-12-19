import ZilberPink.CoverReturnBudget
import ZilberPink.PacketCurvePresentation

/-!
# An affine curve presentation for the actual inverse branch

A coefficient field of subpower degree suffices
for all the sheets at a given index.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

open CycloSpecialization (atValue)

theorem line_equation {m : ℕ} {E : CoeffField} (p : MvPolynomial (Fin (m+1)) E) :
    ∃ F : Polynomial (Polynomial E), ∀ t, atValue F t = specializeHead (p.map (algebraMap E ℂ)) (fun _ => t) := by
  let φ : MvPolynomial (Fin m) E →+* Polynomial E := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  let f := MvPolynomial.finSuccEquiv E m p
  have he (k) : (MvPolynomial.finSuccEquiv ℂ m (p.map (algebraMap E ℂ))).coeff k =
      (f.coeff k).map (algebraMap E ℂ) := by
    ext e
    simp only [f,MvPolynomial.finSuccEquiv_coeff_coeff,MvPolynomial.coeff_map]
  refine ⟨f.map φ,fun t => ?_⟩
  have ht : (Polynomial.eval₂RingHom (algebraMap E ℂ) t).comp φ =
      (MvPolynomial.eval (fun _ : Fin m => t)).comp (MvPolynomial.map (algebraMap E ℂ)) := by
    ext <;> simp [φ]
  ext k
  simp only [atValue,specializeHead,Polynomial.coeff_map,he]
  exact DFunLike.congr_fun ht (f.coeff k)

variable {κ g : ℝ}

theorem exists_branch_field (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hl : dimension N.s = 1) (i : Fin (dimension N.s)) :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (K : CoeffField) (_ : NumberField K),
      Gaussian.field ≤ K ∧ Module.finrank ℚ K ≤ b a ∧ ∀ (E : CoeffField) [NumberField E], K ≤ E →
        ∀ F : N.FineSheet a j (fineRadius u κ a),
          Nonempty (Curve.Presentation E (Curve.branch (ball (x a (j i)) (fineRadius u κ a)) F.lineLift)) := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,hb,h⟩ := exists_common_budget (p := fun a i => p i a) hu.2 hp
  refine ⟨fun a => Module.finrank ℚ Gaussian.field * b a,(subpower_const hu.2 _).mul hb,?_⟩
  filter_upwards [h,eventually_all.mpr he] with a h he
  obtain ⟨K,fK,D,hk,hd,hd',hp⟩ := h
  letI := fK
  let A := Gaussian.field ⊔ K
  have : NumberField A := NumberField.of_module_finite ℚ A
  refine ⟨A,inferInstance,le_sup_left,(IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul_left _ hk),fun E hE hAE F => ?_⟩
  letI := hE
  let U := ball (x a (j i)) (fineRadius u κ a)
  have ht (t : ℂ) (ht : t ∈ U) : (fun _ => t) ∈ ball (x a ∘ j) (fineRadius u κ a) :=
    FineSheet.line_mem hl i (by simpa only [U,mem_ball,dist_eq_norm] using ht)
  have hn : U.Nonempty := ⟨_,mem_ball_self F.pos⟩
  apply Curve.presentation_branch isOpen_ball (convex_ball _ _).isPreconnected hn
  · intro k t h
    have ha : AnalyticAt ℂ (fun v : ℂ => (fun _ : Fin (dimension N.s) => v)) t :=
      analyticAt_pi_iff.mpr fun _ => analyticAt_id
    exact analyticAt_pi_iff.mp ((F.analytic _ (ht t h)).comp ha) k
  intro k
  have hc : ClearPoly E D (b a) (p k a) := fun e => ((hp k).2 e).of_le (le_sup_right.trans hAE)
  obtain ⟨q,hq,_⟩ := hc.exists_preimage hd hd'
  obtain ⟨G,hG⟩ := line_equation q
  rw [← hq] at hG
  have hr : Curve.relation U (fun t => F.lineLift t k) G := by
    intro t h
    rw [hG,← F.projects _ (ht t h)]
    exact (he k).2 _ (F.mem_locus (ht t h))
  refine ⟨G,?_,hr⟩
  obtain ⟨t,h⟩ := hn
  have hn : atValue G t ≠ 0 := by rw [hG]; exact (he k).1 _ (ht t h)
  have hh := Polynomial.natDegree_pos_of_eval₂_root hn (RingHom.id ℂ) (hr t h) (fun _ h => h)
  exact hh.trans_le Polynomial.natDegree_map_le

end
end ZilberPink.Precision.Locus.MaximalSystem
