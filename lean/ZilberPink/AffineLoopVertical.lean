import ZilberPink.AffineLoopPlane
import ZilberPink.RelativePuncturesResultant
import ZilberPink.RelativePuncturesNormalize
import ZilberPink.AffineDensity

/-!
# A constant section over a smaller principal open
-/

namespace ZilberPink.PathCover

open Set Function Filter Coordinates PolynomialOpen MvPolynomial
open scoped Topology unitInterval
noncomputable section

variable {n : ℕ}

abbrev PolyRegion (p : Poly n) := {x : Vec n // eval x p ≠ 0}

structure LineRegion (p : Poly (n+1)) where
  q : Poly n
  nonzero : q ≠ 0
  family : PlaneFamily (PolyRegion q)
  mem : ∀ (x : PolyRegion q) z, z ∉ family.P x ↔ eval (Fin.cons z x.val) p ≠ 0

private theorem motion_div {f : Polynomial (Poly n)} (u : I → Vec n) (hu : Continuous u)
    (hg : ∀ t, u t ∈ good f) (r : I → ℂ) (hr : Continuous r) (hr' : ∀ t, r t ≠ 0)
    (w : ℂ) (hw : ∀ t, w ∉ (roots f (u t)).image (fun z => z / r t)) :
    ∃ E : PlaneMotion, (∀ z, E.map 0 z = z) ∧
      ∀ t, E.follows (fun s => punctured ((roots f (u s)).image (fun z => z / r s))) (fun _ => w) 0 t := by
  classical
  apply PlaneMotion.exists_global
  intro a
  obtain ⟨g,ha,he⟩ := interior_subset (hg a)
  let J := ↥(roots f (u a))
  let q : I → Option J → ℂ := fun t i => i.elim w (fun z => g z (u t) / r t)
  have hi (i : J) : q a (some i) = i.val / r a := by
    change g i (u a) / r a = _
    rw [(ha i).2]
  have hinj : Injective (q a) := by
    rintro (_|i) (_|j) h
    · rfl
    · rw [hi] at h
      exact (hw a (Finset.mem_image.mpr ⟨_,j.property,h.symm⟩)).elim
    · rw [hi] at h
      exact (hw a (Finset.mem_image.mpr ⟨_,i.property,h⟩)).elim
    · rw [hi,hi,div_left_inj' (hr' a)] at h
      exact congrArg some (Subtype.ext h)
  have hq : ∀ᶠ t in 𝓝 a, ContinuousAt q t := by
    have hc (i : J) : ∀ᶠ t in 𝓝 a, ContinuousAt (g i ∘ u) t :=
      (hu.continuousAt.eventually (ha i).1.eventually_analyticAt).mono fun _ h => h.continuousAt.comp hu.continuousAt
    filter_upwards [eventually_all.mpr hc] with t ht
    refine continuousAt_pi.mpr ?_
    rintro (_|i)
    · exact continuousAt_const
    · exact (ht i).div hr.continuousAt (hr' t)
  obtain ⟨E,hE⟩ := PlaneMotion.exists_near hq hinj
  refine ⟨E,?_⟩
  filter_upwards [hE,hu.continuousAt.eventually he] with t ht he'
  refine ⟨fun z => ?_,ht none⟩
  apply not_congr
  simp only [he',Finset.image_image,Finset.mem_coe,Finset.mem_image]
  constructor
  · rintro ⟨j,_,hj⟩
    have hh := ht (some j)
    rw [hi] at hh
    exact ⟨_,j.property,(E.map t).injective (hh.trans hj)⟩
  rintro ⟨y,hy,rfl⟩
  let j : J := ⟨y,hy⟩
  exact ⟨j,Finset.mem_univ _,(ht (some j)).symm.trans (congrArg (E.map t) (hi j))⟩

theorem exists_lineRegion {p : Poly (n+1)} (hp : p ≠ 0) : Nonempty (LineRegion p) := by
  let g := finSuccEquiv ℂ n p
  have hg : g ≠ 0 := fun h => hp ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
  let f := g.integralNormalization
  have hf : f.Monic := Polynomial.monic_integralNormalization hg
  obtain ⟨q,hq,hq'⟩ := exists_good_open f hf
  have he (z : ℂ) (x : Vec n) : g.eval₂ (eval x) z = eval (Fin.cons z x) p := by
    rw [← PrimeChart.eval_cons,show (finSuccEquiv ℂ n).symm g = p from (finSuccEquiv ℂ n).symm_apply_apply p]
  obtain ⟨v,hv⟩ := (PrimeChart.frequently_eval_ne hp 0).exists
  let w := v 0
  let s := g.eval (C w)
  have hs (x : Vec n) : eval x s = eval (Fin.cons w x) p := by
    rw [← he]
    unfold s
    rw [← Polynomial.eval₂_at_apply,eval_C]
  have hs' : s ≠ 0 := by
    intro hz
    apply hv
    rw [← Fin.cons_self_tail v,← hs,hz,map_zero]
  let j := q * g.leadingCoeff * s
  have hj : j ≠ 0 := mul_ne_zero (mul_ne_zero hq (Polynomial.leadingCoeff_ne_zero.mpr hg)) hs'
  have ht (x : PolyRegion j) :
      (eval x.val q ≠ 0 ∧ eval x.val g.leadingCoeff ≠ 0) ∧ eval x.val s ≠ 0 := by
    simpa only [j,map_mul,mul_ne_zero_iff] using x.property
  let r := fun x : PolyRegion j => eval x.val g.leadingCoeff
  let P := fun x : PolyRegion j => (roots f x.val).image (fun z => z / r x)
  have hm (x : PolyRegion j) (z : ℂ) : z ∉ P x ↔ eval (Fin.cons z x.val) p ≠ 0 := by
    have ht' := (ht x).1.2
    have he' : z ∈ P x ↔ r x * z ∈ roots f x.val := by
      unfold P
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t,h,ht⟩
        rwa [mul_comm,← (div_eq_iff ht').mp ht]
      exact fun h => ⟨_,h,(div_eq_iff ht').mpr (mul_comm _ _)⟩
    rw [he',mem_roots hf,← he]
    exact normalize_eval_iff x.val z ht'
  have hw (x : PolyRegion j) : w ∉ P x := (hm x w).mpr ((hs x.val) ▸ (ht x).2)
  refine ⟨⟨j,hj,⟨P,w,hw,fun u => ?_⟩,hm⟩⟩
  exact motion_div (Subtype.val ∘ u) (continuous_subtype_val.comp u.continuous)
    (fun t => hq' _ (ht (u t)).1.1) (r ∘ u)
    ((g.leadingCoeff.continuous_eval.comp continuous_subtype_val).comp u.continuous)
    (fun t => (ht (u t)).1.2) w (fun t => hw (u t))

end
end ZilberPink.PathCover
