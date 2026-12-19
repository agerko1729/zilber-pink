import ZilberPink.InertiaMeridian
import ZilberPink.InertiaBranch
import ZilberPink.ParameterClopenCover

/-!
# A meridian fixes a sheet exactly when the cover has a local section at the end
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Energy.Hermitian

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) {z : punctured P} {b : Place} {a : Loops z}

private theorem path_lift (q : Total z) (x : M.Ω) (hx : M.π x = q.proj) :
    ∃ F : Total z → M.Ω, Continuous F ∧ F q = x ∧ ∀ v, M.π (F v) = v.proj := by
  letI := punctured_simplyConnected P z
  letI := (puncturedCover P z).open_base.locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local (puncturedCover P z).cover.isLocalHomeomorph
  obtain ⟨F,he,hp⟩ := (M.S.cover.existsUnique_continuousMap_lifts
    ⟨Total.proj,continuous_proj⟩ q x hx).exists
  exact ⟨F,F.continuous,he,congrFun hp⟩

private theorem fixed_iff {F : Total z → M.Ω} (hc : Continuous F) (hp : ∀ v, M.π (F v) = v.proj)
    (q : Total z) : F (deck a q) = F q ↔
      M.permutes z a ⟨F (PathCover.point z),hp _⟩ = ⟨F (PathCover.point z),hp _⟩ := by
  letI := punctured_simplyConnected P z
  have hh (v : Total z) (he : F (deck a v) = F v) : ∀ w, F (deck a w) = F w :=
    congrFun (M.S.cover.eq_of_comp_eq (hc.comp (continuous_deck a)) hc
      (funext fun u => (hp _).trans (hp u).symm) v he)
  have ht := monodromy_natural (puncturedCover P z).cover M.S.cover hc hp a.toPath ⟨PathCover.point z,rfl⟩
  rw [punctured_monodromy] at ht
  exact ⟨fun he => Subtype.ext (ht.symm.trans (hh q he _)),
    fun he => hh (PathCover.point z) (ht.trans (congrArg Subtype.val he)) q⟩

theorem branch_iff_fixed (ha : Meridian b a) :
    HasBranch M b ↔ ∃ u : M.layer z, M.permutes z a u = u := by
  classical
  obtain ⟨p,U,D,hD,hU,hnear⟩ := ha.exists_end
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hg)
    obtain ⟨r,⟨q,γ,hγ⟩,hr⟩ := hnear δ hδ
    let L := fun t : unitInterval => b.output (around p r t.val)
    have hi (t) : L t ≠ 0 := norm_pos_iff.mp (hr t.val).1
    have he (t) : ContinuousAt g (L t) ∧ M.π (g (L t)) = (γ t).proj := by
      obtain ⟨hc,hv⟩ := h (mem_ball_zero_iff.mpr (hr t.val).2) (hi t)
      exact ⟨hc,Subtype.ext (hv.trans ((b.input_output _).trans (hγ t).symm))⟩
    have hh : Continuous (g ∘ L) := continuous_iff_continuousAt.mpr fun t =>
      (he t).1.comp ((b.continuous_output (hi t)).comp_of_eq
        (((EndAngle.continuous_around p r).comp continuous_subtype_val).continuousAt (x := t)) rfl)
    obtain ⟨F,hc,h₀,hp⟩ := path_lift M q (g (L 0)) (by simpa using (he 0).2)
    have heq := M.S.cover.eq_of_comp_eq (hc.comp γ.continuous) hh
      (funext fun t => (hp _).trans (he t).2.symm) 0 (by simpa using h₀)
    have hx : F (deck a q) = F q := by
      have h₁ := congrFun heq 1
      change F (γ 1) = g (b.output (around p r 1)) at h₁
      rw [γ.target,EndAngle.around_one] at h₁
      exact h₁.trans h₀.symm
    exact ⟨_,(fixed_iff M hc hp q).mp hx⟩
  rintro ⟨u,hu⟩
  obtain ⟨F,hc,h₀,hp⟩ := path_lift M (PathCover.point z) u.val u.2
  have hd (v) : F (deck a v) = F v := (fixed_iff M hc hp v).mpr (by
    rw [show (⟨F (PathCover.point z),hp _⟩ : M.layer z) = u from Subtype.ext h₀]
    exact hu)
  let G := fun t => if t ∈ D.S.region then F (D.S.lift t) else F (D.T.lift t)
  have hS (t) (ht : t ∈ D.S.region) : G t = F (D.S.lift t) := if_pos ht
  have hT (t) (ht : t ∈ D.T.region) : G t = F (D.T.lift t) := by
    by_cases hs : t ∈ D.S.region
    · rw [hS t hs]
      rcases D.overlap t ⟨hs,ht⟩ with h | h
      · rw [h.2]
      rw [h.2,hD]
      exact (hd _).symm
    exact if_neg hs
  have hlocal (S : Sheet (puncturedCover P z)) (he : ∀ t ∈ S.region, G t = F (S.lift t))
      (t : ℂ) (ht : t ∈ S.region) : ContinuousAt G t ∧ (M.π (G t)).val = t := by
    have hv := S.open_region.mem_nhds ht
    refine ⟨(hc.continuousAt.comp ((S.cont t ht).continuousAt hv)).congr_of_eventuallyEq
      (Filter.Eventually.mono hv he),?_⟩
    rw [he t ht,hp]
    exact S.proj t ht
  refine ⟨G ∘ b.input,?_⟩
  filter_upwards [hU,self_mem_nhdsWithin] with t ht hn
  rw [← D.cover] at ht
  obtain ⟨hc',hp'⟩ := ht.elim (hlocal D.S hS _) (hlocal D.T hT _)
  exact ⟨hc'.comp (b.analytic_input hn).continuousAt,hp'⟩

end
end ZilberPink.RiemannCover.Inertia
