import ZilberPink.LevelReturnLabels

/-!
# Moving inside a curve until every test through the point vanishes on its branch
-/

namespace ZilberPink.RiemannCover.Model

open Set Function Filter Metric PathCover Coordinates PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n d : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

theorem analytic_at_pos (w : M.Ω) : ∃ g : ℂ → Vec (n+1),
    AnalyticAt ℂ g (M.π w).val ∧ g (M.π w).val = M.F.pos w ∧
      ∀ᶠ v in 𝓝 (M.π w).val, g v ∈ M.F.affine ∧ g v 0 = v := by
  choose f hf he using fun i => (M.F.controlled_pos i).germ w
  let g := fun t i => f i t
  have he' : ∀ᶠ t in 𝓝 w, M.F.pos t = g (M.π t).val :=
    (eventually_all.mpr he).mono fun _ h => funext h
  refine ⟨g,analyticAt_pi_iff.mpr hf,he'.self_of_nhds.symm,?_⟩
  have ho := (isOpen_punctured P).isOpenMap_subtype_val.comp M.S.cover.isOpenMap
  refine mem_of_superset (ho.image_mem_nhds he') ?_
  rintro _ ⟨t,ht,rfl⟩
  change g (M.π t).val ∈ M.F.affine ∧ g (M.π t).val 0 = _
  change M.F.pos t = g (M.π t).val at ht
  rw [← ht]
  exact ⟨M.F.pos_mem _,rfl⟩

theorem joined_branch {U : Set (Vec (n+1))} (hu : IsOpen U) {z : Vec (n+1)}
    (hz : z ∈ M.F.affine ∩ U) (b : Vec d) (S : Finset (Pol ((n+1)+d))) :
    ∃ (t : ℂ) (g : ℂ → Vec (n+1)),
      JoinedIn (M.F.affine ∩ U) z (g t) ∧ AnalyticAt ℂ (fun v => Fin.append (g v) b) t ∧
      (∀ᶠ v in 𝓝 t, g v 0 = v) ∧
      ∀ p ∈ S, eval (Fin.append (g t) b) p = 0 → ∀ᶠ v in 𝓝 t, eval (Fin.append (g v) b) p = 0 := by
  obtain ⟨w,hw⟩ := M.F.realized ⟨z,hz.1⟩
  let x := (M.π w).val
  obtain ⟨g,hg,h₀,he⟩ := M.analytic_at_pos w
  have h₁ : g x = z := h₀.trans hw
  let F := fun t => Fin.append (g t) b
  have hF : AnalyticAt ℂ F x := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [F,Fin.append_left] using analyticAt_pi_iff.mp hg i
    | right i => simp only [Fin.append_right]; exact analyticAt_const
  have hp (p : Pol ((n+1)+d)) : ∀ᶠ t in 𝓝[≠] x, eval (F t) p = 0 → ∀ᶠ v in 𝓝 t, eval (F v) p = 0 := by
    have ha : AnalyticAt ℂ (fun t => eval (F t) p) x :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hF) p
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact (h.eventually_nhds.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact h.mono fun _ h he => (h he).elim
  have hh : ∀ᶠ t in 𝓝 x, ContinuousAt g t ∧ g t ∈ M.F.affine ∩ U := by
    filter_upwards [hg.eventually_analyticAt,he,hg.continuousAt.tendsto.eventually (hu.eventually_mem (h₁.symm ▸ hz.2))]
      with t h he ht
    exact ⟨h.continuousAt,he.1,ht⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  have hv := (isOpen_ball.eventually_mem (mem_ball_self (x:=x) hr)).and (hF.eventually_analyticAt.and he.eventually_nhds)
  obtain ⟨v,⟨hv,ha,he⟩,hp⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and ((eventually_all_finset S).mpr (fun p _ => hp p))).exists
  refine ⟨v,g,?_,ha,he.mono fun _ h => h.2,hp⟩
  have hi := ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr⟩).joinedIn _ (mem_ball_self hr) _ hv
  rw [← h₁]
  exact (hi.map_continuousOn (fun _ h => (hs h).1.continuousWithinAt)).mono (image_subset_iff.mpr fun _ h => (hs h).2)

end
end ZilberPink.RiemannCover.Model
