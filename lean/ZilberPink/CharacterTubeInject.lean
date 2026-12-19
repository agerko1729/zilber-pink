import ZilberPink.CharacterTube

/-!
# Vertical loop classes are detected by the total space
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover unitInterval Path.Homotopic.Quotient
namespace Family
variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) (x : B)

theorem retract (u : I × I → B) (hu : Continuous u) (hx : ∀ t, u (0,t) = x) :
    ∃ H : C((I × I) × ℂ,ℂ), (∀ t z, H ((0,t),z) = z) ∧ ∀ p,
      H (p,(D.X (u p)).w.val) = (D.X x).w.val ∧
        ∀ z ∈ punctured (D.X (u p)).P, H (p,z) ∈ punctured (D.X x).P := by
  obtain ⟨H,hH,h⟩ := Slide.retract_square (D.slide u hu) (D.basepoint.comp hu) (fun _ => Finset.mem_insert_self ..)
  refine ⟨H,hH,?_⟩
  rintro ⟨s,t⟩
  obtain ⟨h₁,h₂⟩ := h s t
  change H ((s,t),_) = (D.X (u (0,t))).w.val at h₁
  rw [hx] at h₁
  simp only [comp_apply,hx] at h₂
  refine ⟨h₁,fun z hz => ?_⟩
  by_cases he : z = (D.X (u (s,t))).w.val
  · subst z
    exact h₁.symm ▸ (D.X x).w.property
  exact fun hn => h₂ z (fun hv => (Finset.mem_insert.mp hv).elim he hz) (Finset.mem_insert_of_mem hn)

theorem injective_vertical : Injective (D.vertical x) := by
  apply (reflectsAt_iff (f := D.inclusion x) (x := (D.X x).w)).mp
  intro α hα
  obtain ⟨G⟩ : (α.map (D.inclusion x).continuous).Homotopic
      (Path.refl (D.mark x)) := Path.Homotopic.Quotient.eq.mp hα
  let u := fun p : I × I => (G p).val.1
  let w := fun p : I × I => (G p).val.2
  have hu : Continuous u := continuous_fst.comp (continuous_subtype_val.comp G.continuous)
  have hw : Continuous w := continuous_snd.comp (continuous_subtype_val.comp G.continuous)
  have hx (t) : u (0,t) = x := by unfold u; rw [G.apply_zero]; rfl
  have hw' (p) : w p ∈ punctured (D.X (u p)).P := (G p).property
  obtain ⟨H,hH,he⟩ := D.retract x u hu hx
  have hb (p : I × I) (hp : G p = D.mark x) :
      H (p,w p) = ((D.X x).w).val := by
    have hh : w p = (D.X (u p)).w.val := by unfold w u; rw [hp]; rfl
    rw [hh]
    exact (he p).1
  let F : α.Homotopy (Path.refl ((D.X x).w)) :=
    { toFun := fun p => ⟨H (p,w p),(he p).2 _ (hw' p)⟩
      continuous_toFun := (H.continuous.comp (continuous_id.prodMk hw)).subtype_mk _
      map_zero_left := fun t => by
        apply Subtype.ext
        change H ((0,t),w (0,t)) = (α t).val
        rw [hH]
        unfold w
        rw [G.apply_zero]
        rfl
      map_one_left := fun t => Subtype.ext (hb (1,t) (G.apply_one t))
      prop' := by
        intro s t ht
        change (⟨_,_⟩ : punctured (D.X x).P) = α t
        rcases ht with ht | ht
        · subst t
          rw [α.source]
          exact Subtype.ext (hb (s,0) (G.source s))
        rw [mem_singleton_iff] at ht
        subst t
        rw [α.target]
        exact Subtype.ext (hb (s,1) (G.target s)) }
  exact Path.Homotopic.Quotient.eq.mpr ⟨F⟩
end Family

end
end ZilberPink.Energy.Characters
