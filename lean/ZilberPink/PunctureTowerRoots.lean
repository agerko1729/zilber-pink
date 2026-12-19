import ZilberPink.PunctureTowerSquare

/-!
# A retraction preserving the distinguished section of a monic family
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Filter Set unitInterval
open scoped Topology

variable {n : ℕ} {f : Polynomial (Poly n)} (hm : f.Monic)
  {u : I × I → Vec n} (hc : Continuous u) (hg : ∀ p, u p ∈ good f)

include hm hc hg in
private theorem marked_branches :
    Slide.Branches (fun p => insert (sectionValue f (u p)) (roots f (u p))) := by
  classical
  intro a
  obtain ⟨g,ha,he⟩ := interior_subset (hg a)
  let J := insert (sectionValue f (u a)) (roots f (u a))
  let G := fun j : J => if h : j.val ∈ roots f (u a) then g ⟨j.val,h⟩ ∘ u else sectionValue f ∘ u
  have hj (j : J) : ContinuousAt (G j) a ∧ G j a = j.val := by
    by_cases hj : j.val ∈ roots f (u a)
    · simp only [G,dif_pos hj]
      exact ⟨(ha _).1.continuousAt.comp hc.continuousAt,(ha _).2⟩
    simp only [G,dif_neg hj]
    exact ⟨((continuous_sectionValue f).comp hc).continuousAt,((Finset.mem_insert.mp j.property).resolve_right hj).symm⟩
  refine ⟨G,hj,?_⟩
  filter_upwards [hc.continuousAt.eventually he] with t ht
  ext z
  rw [Finset.mem_insert,ht,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j,_,rfl⟩)
    · let y : J := ⟨sectionValue f (u a),Finset.mem_insert_self ..⟩
      have hy : y.val ∉ roots f (u a) := avoids hm _
      exact ⟨y,Finset.mem_univ _,by simp [G,hy]⟩
    · let y : J := ⟨j.val,Finset.mem_insert_of_mem j.property⟩
      exact ⟨y,Finset.mem_univ _,by simp [G,y,j.property]⟩
  rintro ⟨y,_,rfl⟩
  by_cases hy : y.val ∈ roots f (u a)
  · exact .inr ⟨⟨y.val,hy⟩,Finset.mem_univ _,by simp [G,hy]⟩
  exact .inl (by simp [G,hy])

include hm hc hg in
theorem retract_roots {x : Vec n} (hx : ∀ t, u (0,t) = x) :
    ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ p,
      H (p,sectionValue f (u p)) = sectionValue f x ∧
        ∀ z ∈ punctured (roots f (u p)), H (p,z) ∈ punctured (roots f x) := by
  obtain ⟨H,hH,h⟩ := Slide.retract_square (marked_branches hm hc hg) ((continuous_sectionValue f).comp hc)
    (fun _ => Finset.mem_insert_self ..)
  refine ⟨H,hH,?_⟩
  rintro ⟨s,t⟩
  obtain ⟨h₁,h₂⟩ := h s t
  simp only [Function.comp_apply,hx] at h₁ h₂
  refine ⟨h₁,fun z hz => ?_⟩
  by_cases he : z = sectionValue f (u (s,t))
  · rw [he,h₁]
    exact avoids hm _
  exact fun hn => h₂ z (fun hv => (Finset.mem_insert.mp hv).elim he hz) (Finset.mem_insert_of_mem hn)

end ZilberPink.PathCover.PolynomialOpen
