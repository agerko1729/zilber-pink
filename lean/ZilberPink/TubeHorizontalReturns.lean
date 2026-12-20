import ZilberPink.TubeHorizontalContinuation
import ZilberPink.TotalFamilyRestriction

/-! On any finite set of continued loops the restricted integral atlas has the same Betti matrices as the reference realization. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Set Filter Function Matrix Coordinates Infinitesimal PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : BoundaryFamily.Data E r}
  {s : E} {P : Finset ℂ} {x : punctured P} {F : E × ℂ → Mat r}
  {V : Variation (model P) r} {Γ : Subgroup (RationalChange r)} {O : Set E} {R : Realization V (H.coeff s)}

namespace Atlas

variable (T : Atlas H F w a Q Γ O)

include T in
theorem returns_near (hs : s ∈ O) : ReturnLevel H Γ s :=
  (T.opened.eventually_mem hs).mono fun _ h => (T.fiber _ h).returns

theorem marking_at {t : E} (ht : t ∈ O) {D : Finset ℂ} (hd : H.D t = punctured D)
    {b : punctured D} (hb : b.val = H.x) : BoundaryFamily.mark (T.realize ht hd) b = H.L t := by
  obtain ⟨b,hb'⟩ := b
  change b = H.x at hb
  subst b
  exact T.marked ht hd hb'

theorem loop_near (hs : s ∈ O) (hc : Center H s F x R) (γ : Path x x) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) (D : Finset ℂ) (hd : H.D t = punctured D)
      (b : punctured D) (δ : Path b b), (∀ i, (δ i).val = (γ i).val) →
      (T.restriction ht hd).loopMatrices (classicalLine D) b (.fromPath (.mk δ)) =
        V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) := by
  have hr := (T.fiber s hs).regular
  obtain ⟨M,hm,hh⟩ := exists_path_endpoint hr hc.domain hc.base γ
  have hf : ∀ᶠ t in 𝓝 s, ∃ e : RationalChange r, M t = H.L t * e.l := by
    filter_upwards [hh,T.returns_near hs] with t hm ht
    have hk := hm.1
    rw [←hc.base] at hk
    obtain ⟨e,_,he⟩ := ht _ hk
    exact ⟨e,he⟩
  have h := constant_ratio hr.mark hm hr.det hf
  have ha : AnalyticOnNhd ℂ (H.coeff s) (punctured P) := hc.domain ▸ hr.fibers.self_of_nhds.1
  have he : V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) = (H.L s)⁻¹ * M s := by
    rw [←R.returnMatrix_eq_betti γ]
    change returnMatrix _ γ (BoundaryFamily.mark R x) = _
    rw [←hc.initial,returnMatrix_eq_transport ha,hh.self_of_nhds.2 _ ha _ _ γ (fun _ => rfl)]
  filter_upwards [hh,h] with t hm he' ht D hd b δ hδ
  have hb : b.val = H.x := by simpa only [δ.source,γ.source,←hc.base] using hδ 0
  have hr' := (T.fiber t ht).regular
  have ha' : AnalyticOnNhd ℂ (H.coeff t) (punctured D) := hd ▸ hr'.fibers.self_of_nhds.1
  rw [he,←(T.realize ht hd).returnMatrix_eq_betti δ]
  change returnMatrix _ δ (BoundaryFamily.mark (T.realize ht hd) b) = _
  rw [T.marking_at ht hd hb,returnMatrix_eq_transport ha',hm.2 _ ha' _ _ δ hδ,he',
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hr'.det)]

end Atlas

end
end ZilberPink.Fuchsian.TotalFamily
