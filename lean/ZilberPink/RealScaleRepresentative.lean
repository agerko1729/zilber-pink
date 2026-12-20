import ZilberPink.RealScaleComplex

/-!
# A real solution with any prescribed finite list of nonvanishings
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

namespace Data
variable (D : Data)

open MvPolynomial
variable {D} {m : ℕ} {x : Fin m → D.R}

theorem realPart_reduce {z : D.R}
    (h : Negligible D.L D.u D.g (fun n => ((z.val n).im:ℂ))) : D.reduce (realPart z) = D.reduce z := by
  apply (D.reduce_eq _ _).mpr
  apply h.of_norm_le
  refine .of_forall fun n => ?_
  change ‖((z.val n).re:ℂ) - z.val n‖ ≤ _
  have he : ((z.val n).re:ℂ) - z.val n = -((z.val n).im * Complex.I) := by
    linear_combination Complex.re_add_im (z.val n)
  rw [he,norm_neg,norm_mul,Complex.norm_I,mul_one]

/-- Representatives are real at every index. At almost every index
they satisfy all the fixed complex polynomial equations which held to
negligible error. The coefficients are independent of the index. -/
theorem exact_real_tuple (h : ∀ i, Negligible D.L D.u D.g (fun n => (((x i).val n).im:ℂ))) :
    ∃ y : Fin m → D.R, (∀ i, D.IsReal (y i)) ∧ (∀ i, D.reduce (y i) = D.reduce (x i)) ∧ Exact (D.ev y) := by
  obtain ⟨y,hy,he,hq⟩ := D.exists_tuple (fun i => realPart (x i)) (fun _ => realPart_real _)
  exact ⟨y,hy,fun i => (he i).trans (realPart_reduce (h i)),D.complex_exact hy hq⟩

theorem exists_real_solution (h : ∀ i, Negligible D.L D.u D.g (fun n => (((x i).val n).im:ℂ)))
    (S : Finset (MvPolynomial (Fin m) ℂ)) (hn : ∀ p ∈ S, D.reduce (D.ev x p) ≠ 0) :
    ∃ v : Fin m → ℂ, (∀ i, (v i).im = 0) ∧ (∀ p, D.reduce (D.ev x p) = 0 → eval v p = 0) ∧
      ∀ p ∈ S, eval v p ≠ 0 := by
  obtain ⟨y,hy,he,hq⟩ := exact_real_tuple h
  have ht : ∀ᶠ n in (D.L : Filter ℕ), ∀ p : S, D.coord n (D.ev y p.val) ≠ 0 :=
    eventually_all.mpr fun p => D.coord_ne ((D.ev_reduce he _).trans_ne (hn p.val p.property))
  obtain ⟨n,hv,hu⟩ := (hq.and ht).exists
  refine ⟨D.coord n ∘ y,fun i => ?_,fun p hp => ?_,fun p hp => ?_⟩
  · have hh := congrArg Complex.im ((hy i).at n)
    change -(D.coord n (y i)).im = (D.coord n (y i)).im at hh
    change (D.coord n (y i)).im = 0
    linarith
  · rw [←ev_coord]
    exact hv _ ((D.ev_reduce he _).trans hp)
  rw [←ev_coord]
  exact hu ⟨p,hp⟩
end Data
end
end ZilberPink.Precision.RealScale
