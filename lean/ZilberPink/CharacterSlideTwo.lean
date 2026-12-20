import ZilberPink.CharacterSlideAlexander
import ZilberPink.CharacterSlideCriteria

/-! Two finite punctures and infinity give no ambiguity from slides fixing the punctures individually. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open unitInterval Equations.Filtered

variable {P : Finset ℂ} {x : punctured P} {e : Change ⟨P,x⟩ ⟨P,x⟩}

theorem markSlide_of_two (hs : Slide e) (hp : ∀ t ∈ P, e.map t = t) (hn : P.card ≤ 2) : MarkSlide e := by
  have hu : ∃ u v : ℂ, u ≠ v ∧ e.map u = u ∧ e.map v = v ∧ ∀ t ∈ P, t = u ∨ t = v := by
    rcases show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 by omega with h|h|h
    · obtain ⟨R,hR⟩ := hs.far
      let a : ℝ := 1 + |R| + ‖x.val‖
      have hz : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold a; positivity)]
      have hx : x.val ≠ (a : ℂ) := by
        intro he
        have h' := congrArg norm he
        rw [hz] at h'
        dsimp only [a] at h'
        linarith only [h',abs_nonneg R]
      refine ⟨x.val,a,hx,e.center,hR _ ?_,?_⟩
      · rw [hz]; dsimp only [a]; linarith only [le_abs_self R,norm_nonneg x.val]
      simp [Finset.card_eq_zero.mp h]
    · obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
      have hz : u ∈ P := by simp [hu]
      exact ⟨x.val,u,fun he => x.property (he.symm ▸ hz),e.center,hp u hz,by simp [hu]⟩
    obtain ⟨u,v,hv,he⟩ := Finset.card_eq_two.mp h
    exact ⟨u,v,hv,hp u (by simp [he]),hp v (by simp [he]),by simp [he]⟩
  obtain ⟨u,v,hne,hu,hv,hcover⟩ := hu
  obtain ⟨F,h₀,h₁,hfix,hi⟩ := exists_isotopy e.map hs.far u hu
  let G : I × ℂ → ℂ := fun p => (F p - u) * ((v-u) / (F (p.1,v)-u)) + u
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
  have ha (t : I) : F (t,v) - u ≠ 0 := sub_ne_zero.mpr (fun h => hne ((hi t) ((hfix t).trans h.symm)))
  have hg : Continuous G := ((F.continuous.sub continuous_const).mul (continuous_const.div
    ((F.continuous.comp (continuous_fst.prodMk continuous_const)).sub continuous_const) (fun t => ha t.1))).add continuous_const
  have hG (t : I) : Injective (fun z => G (t,z)) := by
    intro a b h
    exact hi t (sub_left_inj.mp (mul_right_cancel₀ (div_ne_zero hvu (ha t)) (add_right_cancel h)))
  have he (t : I) (z : ℂ) (hz : z ∈ P) : G (t,z) = z := by
    rcases hcover z hz with h | h
    · simp [G,h,hfix]
    simp only [G,h,mul_div_cancel₀ _ (ha t),sub_add_cancel]
  have hP (t : I) (z : punctured P) : G (t,z.val) ∉ P := by
    intro h
    exact z.property ((hG t (he t _ h)) ▸ h)
  refine markSlide_of_homotopy hs hp {
    toFun := fun p => ⟨G (p.1,p.2.val),hP _ _⟩
    continuous_toFun := (hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro z
    apply Subtype.ext
    change G (0,z.val) = z.val
    simp [G,h₀,hvu]
  intro z
  apply Subtype.ext
  change G (1,z.val) = e.map z.val
  simp [G,h₁,hv,hvu]

variable (V : Variation (model P) r)

theorem orbit_of_two (x : punctured P) (hn : P.card ≤ 2) :
    orbit V x = {fun g => (V.loopMatrices (classicalLine P) x g).trace} := by
  refine subset_antisymm ?_ (singleton_subset_iff.mpr ?_)
  · rintro χ ⟨e,he,hu,hg⟩
    exact funext fun g => (hg g).trans ((markSlide_of_two he hu hn).betti g)
  exact ⟨Change.refl _,slide_refl _,fun _ _ => rfl,fun _ => by rw [Change.loops_refl]; rfl⟩

theorem cyclic_of_two (x : punctured P) (hn : P.card ≤ 2) : Cyclic V x :=
  (finite_iff_cyclic V x).mp (by rw [orbit_of_two V x hn]; exact finite_singleton _)

theorem singleton_iff_countable {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A)
    (hA : NormalSplit P A d) (x : punctured P) (hn : P.card ≤ 2) :
    AdjointMotion.characters C hA x = {fun g => (V.loopMatrices (classicalLine P) x g).trace} ↔ CountableTraces V x :=
  ⟨fun h => ((finite_characters_iff C hA x).mp (by rw [h];exact finite_singleton _)).1,
    fun h => (characters_eq C hA h).trans (orbit_of_two V x hn)⟩

end
end ZilberPink.CharacterSlide
