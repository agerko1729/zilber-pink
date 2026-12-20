import ZilberPink.CharacterSlideAlexander
import ZilberPink.CharacterConjugation

/-! The full ordered configuration family with a fixed ordinary mark realizes each site-fixing slide. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Filter Energy.Characters MeridianOrbit PathCover unitInterval
open scoped Topology

variable {q : ℕ} {w : ℂ}

def domain (q : ℕ) (w : ℂ) : Set (Vec q) := {v | Injective v ∧ ∀ i, v i ≠ w}

theorem open_domain (q : ℕ) (w : ℂ) : IsOpen (domain q w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have h : ∀ᶠ t in 𝓝 a, ∀ i j, i ≠ j → t i ≠ t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem (ha.1.ne he)).mono
      fun _ ht _ => ht
  have hw : ∀ᶠ t in 𝓝 a, ∀ i, t i ≠ w := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually_ne (ha.2 i)
  filter_upwards [h,hw] with t ht he
  exact ⟨fun _ _ h' => by_contra fun hn => ht _ _ hn h',he⟩

def universal (q : ℕ) (w : ℂ) : Family (domain q w) q where
  X a := ⟨Finset.univ.image a.val,⟨w,by
    rintro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact a.property.2 i hi⟩⟩
  basepoint := continuous_const
  sites a := ⟨a.val,a.property.1⟩
  cover _ := by simp
  branch _ a := a.val
  center _ := rfl
  local_branch _ := Eventually.of_forall fun _ => ⟨continuous_subtype_val.continuousAt,by simp⟩

theorem realizes_slide (a : domain q w) (e : Change ((universal q w).X a) ((universal q w).X a))
    (he : Slide e) (hu : ∀ t ∈ ((universal q w).X a).P, e.map t = t) :
    ∃ g, (universal q w).action a g = e.loops := by
  let D := universal q w
  obtain ⟨H,h₀,h₁,hw,hi⟩ := exists_isotopy e.map he.far w e.center
  let f : I → Vec q := fun t i => H (t,a.val i)
  have hf (t) : f t ∈ domain q w := ⟨(hi t).comp a.property.1,fun i h => a.property.2 i ((hi t) (h.trans (hw t).symm))⟩
  let δ : Path a a := {
    toFun := fun t => ⟨f t,hf t⟩
    continuous_toFun := (continuous_pi fun i => H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    source' := Subtype.ext (funext fun i => h₀ _)
    target' := Subtype.ext (funext fun i => (h₁ _).trans (hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) }
  let g := FundamentalGroup.fromPath (.mk δ)
  refine ⟨g,DFunLike.ext _ _ fun u => ?_⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  change FundamentalGroup.fromPath (.mk γ) = u at hγ
  subst u
  have hk (p : I × I) : H (p.1,(γ p.2).val) ∈ punctured (D.X (δ p.1)).P := by
    rintro h
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp h
    exact (γ p.2).property (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(hi _) h⟩)
  let F : C(I × I,D.Tube) := ⟨fun p => ⟨(δ p.1,H (p.1,(γ p.2).val)),hk p⟩,
    ((δ.continuous.comp continuous_fst).prodMk
      (H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))))).subtype_mk _⟩
  let edge₀ := γ.map (D.inclusion a).continuous
  let edge₁ := (e.onPath γ).map (D.inclusion a).continuous
  let κ := δ.map D.mark.continuous
  have hL (t) : F (0,t) = edge₀ t := Subtype.ext (Prod.ext δ.source (h₀ _))
  have hR (t) : F (1,t) = edge₁ t := Subtype.ext (Prod.ext δ.target (h₁ _))
  have ha (t) : F (t,0) = κ t := by
    apply Subtype.ext
    change (δ t,H (t,(γ 0).val)) = (δ t,w)
    rw [γ.source]
    exact Prod.ext rfl (hw t)
  have hb (t) : F (t,1) = κ t := by
    apply Subtype.ext
    change (δ t,H (t,(γ 1).val)) = (δ t,w)
    rw [γ.target]
    exact Prod.ext rfl (hw t)
  have hh := commute_square F hL hR ha hb
  apply (D.splitExact a).faithful
  change D.vertical a ((D.splitExact a).conjugation (D.sectionLoops a g) _) = _
  rw [(D.splitExact a).conjugation_val,e.loops_apply]
  exact (eq_mul_inv_iff_mul_eq.mpr hh.symm).symm

end
end ZilberPink.CharacterSlide
