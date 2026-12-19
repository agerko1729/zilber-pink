import ZilberPink.LevelReturnCover
import ZilberPink.LevelReturnPull

/-!
# Continuing polynomial equations from an accumulating branch
-/

namespace ZilberPink.LevelReturn

open Set Function Filter Trace RiemannCover
open scoped Topology
noncomputable section
open Coordinates Metric PathCover

theorem ball_accumulates {d : ℕ} (hd : 0 < d) {b : Vec d} {R : ℝ} (t : ball b R) :
    ∃ᶠ v in 𝓝 t, v ≠ t := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  by_contra! h
  have hh : ∀ᶠ v in 𝓝 t.val, v = t.val := by
    refine mem_of_superset (isOpen_ball.isOpenMap_subtype_val.image_mem_nhds h) ?_
    rintro _ ⟨u,hu,rfl⟩
    exact congrArg Subtype.val hu
  obtain ⟨_,he,hn⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a:=t.val) (s:={t.val}ᶜ))).exists
  exact hn he

theorem controlled_zero {P : Finset ℂ} {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω]
    {f : M.Ω → ℂ} (hf : M.S.Controlled f) {T : Type} [TopologicalSpace T] {s : T} {l : T → M.Ω}
    (hl : ContinuousAt l s) (hn : ∃ᶠ t in 𝓝 s, l t ≠ l s) (hz : ∀ᶠ t in 𝓝 s, f (l t) = 0) :
    ∀ y, f y = 0 := by
  have hc : Continuous (Subtype.val ∘ M.π) := continuous_subtype_val.comp M.S.cover.continuous
  apply Energy.Characters.Equation.analytic_on_cover hc
    ((isOpen_punctured P).isOpenMap_subtype_val.comp M.S.cover.isOpenMap) hf.germ (b:=l s)
  obtain ⟨g,hg,he⟩ := hf.germ (l s)
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
  · filter_upwards [he,(hc.tendsto _).eventually h] with y he h
    exact he.trans h
  have h' := (hc.tendsto (l s)).eventually (eventually_nhdsWithin_iff.mp h)
  obtain ⟨e,hm,he'⟩ := M.S.cover.isLocalHomeomorph (l s)
  obtain ⟨v,hv,hz,he,h',hmem⟩ := (hn.and_eventually (hz.and (hl.tendsto.eventually
    (he.and (h'.and (e.open_source.eventually_mem hm)))))).exists
  have hp : (M.π (l v)).val ≠ (M.π (l s)).val := fun hh =>
    hv (e.injOn hmem hm (by rw [← he']; exact Subtype.ext hh))
  exact (h' hp (he.symm.trans hz)).elim

end
end ZilberPink.LevelReturn
