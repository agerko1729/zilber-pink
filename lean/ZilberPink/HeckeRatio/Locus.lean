import ZilberPink.HeckeRatio.Bounds
import ZilberPink.HeckeRatio.Meromorphic

/-!
# Discriminant ratios over a plane equation

A proper plane locus is covered by finitely many curves and
points. If the diagonal is absent as a component, its
intersection with the locus is finite.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Set Coordinates TriangleCusp
noncomputable section

theorem diagonal_finite (F : MvPolynomial (Fin 2) Coeff)
    (h : ∃ v : ℂ, aeval ![v,v] F ≠ 0) :
    {v : ℂ | aeval ![v,v] F = 0}.Finite := by
  let p : Polynomial ℂ := eval₂ (Polynomial.C.comp (algebraMap Coeff ℂ)) (fun _ => Polynomial.X) F
  have hp (x : ℂ) : p.eval x = aeval ![x,x] F := by
    have he : (Polynomial.evalRingHom x).comp
        (eval₂Hom (Polynomial.C.comp (algebraMap Coeff ℂ)) (fun _ : Fin 2 => Polynomial.X)) =
        eval₂Hom (algebraMap Coeff ℂ) ![x,x] := by
      ext i
      · simp
      fin_cases i <;> simp
    exact DFunLike.congr_fun he F
  have hn : p ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    intro he
    rw [←hp,he,Polynomial.eval_zero] at hx
    exact hx rfl
  simpa only [Polynomial.IsRoot,hp] using Polynomial.finite_setOf_isRoot hn

/-- A single point off the locus suffices for a cover by proper subvarieties. -/
theorem proper_plane_cover (F : MvPolynomial (Fin 2) Coeff) (h : ∃ x y : ℂ, aeval ![x,y] F ≠ 0) :
    ∃ T : Finset (Subvariety (target 2).X), (∀ Y ∈ T, Y < whole (target 2).X) ∧
      ∀ x y : ℂ, aeval ![x,y] F = 0 → ∃ Y ∈ T, into ![x+768,y+768] ∈ (Y : Set _) := by
  classical
  let G : MvPolynomial (Fin 2) ℂ := eval₂ (C.comp (algebraMap Coeff ℂ)) (fun i => X i-C 768) F
  have he (x y : ℂ) : eval ![x+768,y+768] G = aeval ![x,y] F := by
    have hp : (eval ![x+768,y+768]).comp
        (eval₂Hom (C.comp (algebraMap Coeff ℂ)) (fun i : Fin 2 => X i-C 768)) =
        eval₂Hom (algebraMap Coeff ℂ) ![x,y] := by
      ext i
      · simp
      fin_cases i <;> simp
    exact DFunLike.congr_fun hp F
  let S : Set (target 2).X := {u | eval (AffinePrincipal.back 1 u).val G = 0}
  have hS : IsClosed S := AffinePrincipal.closed_zero _ _ _
  have hv (x y : ℂ) : into ![x+768,y+768] ∈ S ↔ aeval ![x,y] F = 0 := by
    simp only [S,mem_setOf_eq,into,AffinePrincipal.back_into,he]
  have hc (Y : Subvariety (target 2).X) (hy : Y ∈ maximalMembers (inside S)) : Y < whole (target 2).X := by
    have hn : Y ≠ whole (target 2).X := by
      obtain ⟨x,y,hx⟩ := h
      intro hh
      rw [hh] at hy
      exact hx ((hv x y).mp (hy.1 (mem_univ _)))
    exact lt_of_le_of_ne (show Y ≤ whole _ from subset_univ _) hn
  letI := (target 2).M.noetherian
  have hf := finite_maximalMembers_inside hS
  refine ⟨hf.toFinset,fun Y hy => hc Y (hf.mem_toFinset.mp hy),fun x y hxy => ?_⟩
  obtain ⟨Y,hy,hY⟩ := exists_maximal_inside hS (show point _ ∈ inside S from singleton_subset_iff.mpr ((hv x y).mpr hxy))
  exact ⟨Y,hf.mem_toFinset.mpr hy,hY rfl⟩

theorem plane_curves (F : MvPolynomial (Fin 2) Coeff) (h : ∃ v : ℂ, aeval ![v,v] F ≠ 0) :
    ∃ T : Finset (Subvariety (target 2).X), (∀ Y ∈ T, sdim Y ≤ 1) ∧
      ∀ x y : ℂ, aeval ![x,y] F = 0 → ∃ Y ∈ T, into ![x+768,y+768] ∈ (Y : Set _) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨T, hT, hF⟩ := proper_plane_cover F ⟨v, v, hv⟩
  refine ⟨T, ?_, hF⟩
  intro Y hy
  have ht := sdim_strictMono (target 2).smooth.1 (hT Y hy)
  rw [show sdim (whole (target 2).X) = 2 from AffinePrincipal.dimension _ _] at ht
  omega

theorem plane_countable (F : MvPolynomial (Fin 2) Coeff)
    (h : ∃ v : ℂ, aeval ![v,v] F ≠ 0) (c : ℂ) :
    {x | ∃ y, aeval ![x,y] F = 0 ∧ Continuation.Occurs c (x+768) (y+768)}.Countable := by
  obtain ⟨T,hc,hv⟩ := plane_curves F h
  have hh := T.finite_toSet.countable.biUnion fun Y hy =>
    (Continuation.countable_curve Y (hc Y hy) c).image (fun x => x-768)
  apply ((diagonal_finite F h).countable.union hh).mono
  rintro x ⟨y,hxy,ht⟩
  by_cases ha : x = y
  · subst y;exact .inl hxy
  obtain ⟨Y,hy,hY⟩ := hv x y hxy
  right
  exact mem_iUnion₂.mpr ⟨Y,hy,x+768,⟨y+768,hY,fun h => ha (add_right_cancel h),ht⟩,add_sub_cancel_right ..⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

/-!
# Fixed-ratio branches avoid plane curves

Use the reciprocal of the shifted invariant as local parameter.
The discriminant has a simple zero, so each rescaling gives a
holomorphic second parameter. Unless the plane equation vanishes
on the diagonal it cannot hold along the rescaled branch.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open MvPolynomial Coordinates Set Filter Pole TriangleCusp
open scoped Topology
noncomputable section

private theorem rescale (D : ℂ → ℂ) (hD : AnalyticAt ℂ D 0) (hd : D 0 = 1) (a : ℂ) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = a ∧ ∀ᶠ s in 𝓝 0, v s * D (s*v s) = a*D s := by
  let f := fun s => s*D s
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul hD
  have h₀ : f 0 = 0 := zero_mul _
  have he : deriv f 0 ≠ 0 := by
    have hh := ((hasDerivAt_id (0:ℂ)).mul hD.differentiableAt.hasDerivAt).deriv
    change deriv f 0 = _ at hh
    simp [hd] at hh
    rw [hh]
    exact one_ne_zero
  let F := hf.hasStrictDerivAt.localInverse _ _ _ he
  have hF : AnalyticAt ℂ F 0 := by simpa only [h₀] using hf.analyticAt_localInverse he
  have ht : F 0 = 0 := by simpa only [h₀] using (hf.hasStrictDerivAt.eventually_left_inverse he).self_of_nhds
  have hu := hf.hasStrictDerivAt.eventually_right_inverse he
  rw [h₀] at hu
  let g := fun s => F (a*f s)
  have hk : AnalyticAt ℂ (fun s => a*f s) 0 := analyticAt_const.mul hf
  have hk' : a*f 0 = 0 := by simp [h₀]
  have hg : AnalyticAt ℂ g 0 := hF.comp_of_eq hk hk'
  have h' : g 0 = 0 := by simp [g,h₀,ht]
  have hh : AnalyticAt ℂ (fun s => D (g s)) 0 := hD.comp_of_eq hg h'
  have hn : D (g 0) ≠ 0 := by simp [h',hd]
  let v := fun s => a*D s/D (g s)
  have hv : AnalyticAt ℂ v 0 := (analyticAt_const.mul hD).div hh hn
  refine ⟨v,hv,by simp [v,h',hd],?_⟩
  have hlim : Tendsto (fun s => a*f s) (𝓝 0) (𝓝 0) := by simpa only [hk'] using hk.continuousAt.tendsto
  filter_upwards [hlim.eventually hu,hh.continuousAt.eventually_ne hn] with s hs hs'
  change g s*D (g s) = a*(s*D s) at hs
  have hi : s*v s = g s := by
    unfold v
    rw [←mul_div_assoc,div_eq_iff hs',hs]
    ring
  rw [hi]
  exact div_mul_cancel₀ _ hs'

theorem fixed_branch (F : MvPolynomial (Fin 2) Coeff) (h : ∃ v : ℂ, aeval ![v,v] F ≠ 0)
    (L : ℂ) (hL : L ≠ 0) :
    ∃ z w v : ℂ → ℂ, Tendsto (fun s => (z s).im) edge atTop ∧ Tendsto (fun s => (w s).im) edge atTop ∧
      AnalyticAt ℂ v 0 ∧ v 0 = L ∧
      (∀ᶠ s in edge, Delta.J (z s) = s⁻¹ ∧ Delta.J (w s) = (s*v s)⁻¹ ∧ disc (w s) = L*disc (z s)) ∧
      ¬∀ᶠ s in edge, aeval ![s⁻¹,(s*v s)⁻¹] F = 0 := by
  have h₁ : HasPole (fun s => s⁻¹) 1 1 := by
    refine ⟨by decide,one_ne_zero,fun _ => 1,analyticAt_const,rfl,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [pow_one,inv_mul_cancel₀ hs]
  obtain ⟨A⟩ := h₁.lift
  obtain ⟨v,hv,hv₀,he⟩ := rescale A.D A.hD (by simpa using A.eD) L
  let z := Pole.period 1 A.L
  have hz : Tendsto (fun s => (z s).im) edge atTop := high (by decide) A.hL
  have hg : Tendsto (fun s => s*v s) edge edge := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuousAt_id.mul hv.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      (hv.continuousAt.eventually_ne (hv₀.symm ▸ hL)).filter_mono nhdsWithin_le_nhds] with s hs ht
    exact mul_ne_zero hs ht
  let w := fun s => z (s*v s)
  have hw : Tendsto (fun s => (w s).im) edge atTop := hz.comp hg
  have hu : ∀ᶠ s in edge, Delta.J (z s) = s⁻¹ ∧ Delta.J (w s) = (s*v s)⁻¹ ∧ disc (w s) = L * disc (z s) := by
    filter_upwards [A.J_value,hg.eventually A.J_value,A.disc_value,hg.eventually A.disc_value,
      he.filter_mono nhdsWithin_le_nhds] with s h₂ h₃ h₄ h₅ h₆
    refine ⟨h₂,h₃,?_⟩
    unfold w z
    rw [h₄,h₅,pow_one,pow_one,mul_assoc,h₆]
    ring
  refine ⟨z,w,v,hz,hw,hv,hv₀,hu,fun hh => h₁.escapes (plane_countable F h L⁻¹) ?_⟩
  filter_upwards [hz.eventually (eventually_gt_atTop 0),hw.eventually (eventually_gt_atTop 0),hu,hh]
    with s hs ht hh₁ hh₂ hh₃
  apply hh₃
  refine ⟨_,hh₂,z s,w s,hs,ht,?_,?_,?_⟩
  · rw [hh₁.1]
  · rw [hh₁.2.1]
  rw [hh₁.2.2,←mul_assoc,inv_mul_cancel₀ hL,one_mul]

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
