import ZilberPink.SpectrumCoverPower

/-!
# Placing a nonnegative configuration in the unit interval
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites

def squeeze (x : ℂ) := x / (1+x)

def squeezed (P : Finset ℂ) := insert 1 (P.image squeeze)

private theorem left {z : ℂ} (h : z ≠ 1) : squeeze (z/(1-z)) = z := by
  have hn := sub_ne_zero.mpr h.symm
  have he : 1+z/(1-z) = 1/(1-z) := by field_simp;ring
  rw [squeeze,he,div_div_div_cancel_right₀ hn,div_one]

theorem of_squeezed (h : OmissionTest (squeezed P)) : OmissionTest P := by
  have hn {z : ℂ} (hz : z ∉ squeezed P) : z ≠ 1 := fun he => hz (he ▸ Finset.mem_insert_self ..)
  let e : LineSubstitution (squeezed P) P :=
    { num := Polynomial.X
      den := 1 - Polynomial.X
      nonzero := fun t ht => by
        simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
        exact sub_ne_zero.mpr (hn ht).symm
      values := fun t ht => by
        simp only [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
        intro he
        apply ht
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,he,left (hn ht)⟩) }
  have he (x : Space (squeezed P)) : squeeze (coord (e.onModel x)) = coord x := by
    simpa [e,LineSubstitution.onModel,LineSubstitution.value] using left (hn (coord_notMem x))
  apply OmissionTest.of_nonconstant e.regular h
  obtain ⟨u,hu,v,hv,hne⟩ := (squeezed P).finite_toSet.infinite_compl.nontrivial
  refine ⟨of u hu,of v hv,fun hh => hne ?_⟩
  exact (he _).symm.trans ((congrArg (squeeze ∘ coord) hh).trans (he _))

theorem squeezed_range (h : Normalized P) (hp : ∀ x ∈ P, 0 ≤ x.re) {z : ℂ} (hz : z ∈ squeezed P) :
    ∃ t ∈ Icc (0:ℝ) 1, z = t := by
  rcases Finset.mem_insert.mp hz with rfl|hv
  · exact ⟨1,by simp,rfl⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  have hu := hp x hx
  have hv : x = (x.re:ℂ) := Complex.ext rfl (h.2.2.1 x hx)
  refine ⟨x.re/(1+x.re),⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,?_⟩
  push_cast
  exact congrArg squeeze hv

theorem squeezed_algebraic (h : Normalized P) (hp : ∀ x ∈ P, 0 ≤ x.re) {z : ℂ}
    (hz : z ∈ squeezed P) (ha : IsAlgebraic ℚ z) : z = 0 ∨ z = 1 ∨ z = 1/2 := by
  rcases Finset.mem_insert.mp hz with rfl|hv
  · exact .inr (.inl rfl)
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hv
  have hn : 1+x ≠ 0 := by
    intro hh
    have ht := congrArg Complex.re hh
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at ht
    linarith [hp x hx]
  have hw : x = z / (1-z) := by
    rw [←he,squeeze,show 1-x/(1+x) = 1/(1+x) by field_simp;ring,div_div_div_cancel_right₀ hn,div_one]
  have hh : IsAlgebraic ℚ x := by
    rw [hw]
    let K := algebraicClosure ℚ ℂ
    have hu : z ∈ K := mem_algebraicClosure_iff.mpr ha
    exact mem_algebraicClosure_iff.mp (K.div_mem hu (K.sub_mem K.one_mem hu))
  rcases h.2.2.2 x hx hh with rfl|rfl
  · left;rw [←he];norm_num [squeeze]
  right;right;rw [←he];norm_num [squeeze]

end RealSites
end
end ZilberPink.ScottMotion
