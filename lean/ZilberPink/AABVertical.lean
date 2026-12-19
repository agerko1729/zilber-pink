import ZilberPink.AABTransport
import ZilberPink.AABSquare

/-!
# Replacing a lifted loop by a vertical loop

A motion of the punctured fibers carries the section along
the base path. The underlying base is affine space, so
the horizontal edge of the resulting square contracts.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Function Coordinates unitInterval Path.Homotopic.Quotient

variable {n : ℕ} {f : Polynomial (Poly n)} (hm : f.Monic) (x : Vec n)

noncomputable def fiberPoint : punctured (roots f x) := ⟨sectionValue f x,avoids hm x⟩

theorem class_vertical (γ : Path (atSection hm x) (atSection hm x))
    (hg : ∀ t, (γ t).val ∈ overGood f) :
    ∃ α : Path (fiberPoint hm x) (fiberPoint hm x), mk (α.map (atFiber hm x).continuous) = mk γ := by
  let u : I → Vec n := fun t => Fin.tail (γ t).val
  let w : I → ℂ := fun t => (γ t).val 0
  have hu : Continuous u := continuous_pi fun i => (continuous_apply i.succ).comp (continuous_subtype_val.comp γ.continuous)
  have hw : Continuous w := (continuous_apply _).comp (continuous_subtype_val.comp γ.continuous)
  have ha : u 0 = x := by unfold u; rw [γ.source]; rfl
  have hb : u 1 = x := by unfold u; rw [γ.target]; rfl
  have hc : w 0 = sectionValue f x := by unfold w; rw [γ.source]; rfl
  have hd : w 1 = sectionValue f x := by unfold w; rw [γ.target]; rfl
  have hp (t) : w t ∈ punctured (roots f (u t)) :=
    (mem_region hm).mp (by rw [show Fin.cons (w t) (u t) = (γ t).val from Fin.cons_self_tail _]; exact (γ t).property)
  obtain ⟨E,h₀,hE⟩ := transport_over_path hm hu hg
  simp only [PlaneMotion.follows,comp_apply,ha] at hE
  let v : I → ℂ := fun t => (E.map t).symm (w t)
  have hv : Continuous v := E.joint_inverse.comp (continuous_id.prodMk hw)
  have he (t) : E.map t (v t) = w t := (E.map t).apply_symm_apply _
  have hv' (t) : v t ∈ punctured (roots f x) := ((hE t).1 _).mp (by rw [he]; exact hp t)
  have hv₀ : v 0 = sectionValue f x := (h₀ _).symm.trans ((he 0).trans hc)
  have hv₁ : v 1 = sectionValue f x := (E.map 1).injective (by rw [he,hd,(hE 1).2,hb])
  let α : Path (fiberPoint hm x) (fiberPoint hm x) :=
    { toFun := fun t => ⟨v t,hv' t⟩
      continuous_toFun := hv.subtype_mk _
      source' := Subtype.ext hv₀
      target' := Subtype.ext hv₁ }
  let β : Path x x := ⟨⟨u,hu⟩,ha,hb⟩
  have hβ : mk (β.map (atSection hm).continuous) = refl (atSection hm x) := by
    have hpath : mk β = refl x := Subsingleton.elim _ _
    exact congrArg (fun p : Path.Homotopic.Quotient x x => p.map (atSection hm)) hpath
  let F : C(I × I,region f) :=
    { toFun := fun t => ⟨Fin.cons (E.map t.1 (v t.2)) (u t.1),(mem_region hm).mpr (((hE t.1).1 _).mpr (hv' t.2))⟩
      continuous_toFun := by
        have h : Continuous (fun t : I × I => E.map t.1 (v t.2)) :=
          E.joint.comp (continuous_fst.prodMk (hv.comp continuous_snd))
        fun_prop }
  refine ⟨α,(class_of_square F ?_ ?_ ?_ hβ).symm⟩
  · intro t
    apply Subtype.ext
    change Fin.cons (E.map t (v t)) (u t) = (γ t).val
    rw [he]
    exact Fin.cons_self_tail _
  · intro t
    apply Subtype.ext
    change (Fin.cons (E.map 0 (v t)) (u 0) : Vec (n+1)) = Fin.cons (v t) x
    rw [h₀,ha]
  · intro t
    apply Subtype.ext
    change (Fin.cons (E.map t (v 1)) (u t) : Vec (n+1)) = Fin.cons (sectionValue f (u t)) (u t)
    rw [hv₁,(hE t).2]

end ZilberPink.PathCover.PolynomialOpen
