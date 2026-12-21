import ZilberPink.BKUCutCurveModel
import ZilberPink.BKUAnchorSpecials
import ZilberPink.SpinSliceDrop
import ZilberPink.SmoothSpecial
import ZilberPink.CurveCriterion

/-!
# Special divisors detected on arithmetic curves

A smooth curve defined over the algebraic numbers can meet a
given special divisor while leaving its closed transported locus.
No arithmeticity of the divisor or the variation is assumed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X}

theorem exists_arithmetic_curve_drop_avoiding (hb : B.M.StableOverAlgebraics)
    (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = sdim (whole B.X))
    {D : Set B.X} (hD : IsClosed D) (hn : ¬ (Y : Set B.X) ⊆ D) :
    ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f) (x : A.X),
      sdim (whole A.X) = 1 ∧ (∀ σ u, f (ha.act σ u) = hb.act σ (f u)) ∧
      Injective f ∧ f x ∈ (Y : Set B.X) \ D ∧ point x ∈ (V.pullback hf).data.special ∧
      (V.pullback hf).pointOrbitRank x < (V.pullback hf).data.a (whole A.X) := by
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest Y).1
  let S := V.transported y (V.markedGroup y y)
  have hS : IsClosed S := V.closedTransported B.smooth y y (V.covers y)
  have hYS : Y ∈ maximalMembers (inside S) :=
    (V.special_iff_maximal_transported_smooth B.smooth hy (V.covers y) hm).mp hY
  obtain ⟨C,L,x,u,_,hc,hx,hu⟩ := CutCurve.exists_curve hb hd hS hYS hD hn
  have hdim := L.dimension.trans hc
  let W := V.pullback L.regular
  have hxS : L.val x ∈ S := hYS.1 hx.1
  have hlt : point x < whole L.obj.X := by
    refine lt_of_le_of_ne (le_whole _) fun he => ?_
    have h : u ∈ (point x : Set L.obj.X) := by rw [he]; exact mem_univ _
    exact hu (show L.val u ∈ S from (mem_singleton_iff.mp h).symm ▸ hxS)
  have hsp : point x ∈ W.data.special := by
    intro Z hZ he
    have hwhole : Z = whole L.obj.X := by
      by_contra hne
      have hh := sdim_strictMono L.obj.smooth.1
      have h₁ := hh hZ
      have h₂ := hh (lt_of_le_of_ne (le_whole Z) hne)
      have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
      omega
    subst Z
    obtain ⟨a,ha,hm'⟩ := (W.group_isGreatest (point x)).1
    change a = x at ha
    subst a
    have hw := W.subset_transported_of_max_smooth L.obj.smooth (Y:=whole L.obj.X)
      (mem_univ x) (W.covers x) (hm'.trans he.symm) (mem_univ u)
    apply hu
    apply V.transported_subset_of_mem (V.covers (L.val x)) hxS
    exact (V.mem_transported_iff (V.covers (L.val u))).mpr ((W.mem_transported_iff (W.covers u)).mp hw)
  have h := W.domain_lt_of_special_smooth L.obj.smooth hsp hlt
  rw [W.domain_point] at h
  exact ⟨L.obj,L.stable,L.val,L.regular,x,hdim,L.act_val,L.val_injective,hx,hsp,h⟩

theorem exists_arithmetic_curve_drop (hb : B.M.StableOverAlgebraics)
    (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = sdim (whole B.X)) :
    ∃ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f) (x : A.X),
      sdim (whole A.X) = 1 ∧ (∀ σ u, f (ha.act σ u) = hb.act σ (f u)) ∧
      f x ∈ (Y : Set B.X) ∧ point x ∈ (V.pullback hf).data.special ∧
      (V.pullback hf).pointOrbitRank x < (V.pullback hf).data.a (whole A.X) := by
  obtain ⟨A,ha,f,hf,x,hc,he,_,hx,hsp,hr⟩ := V.exists_arithmetic_curve_drop_avoiding hb hY hd
    isClosed_empty (fun h => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp h))
  exact ⟨A,ha,f,hf,x,hc,he,hx.1,hsp,hr⟩

/-- It suffices to know arithmeticity of the strict point drops on
injective equivariant curve restrictions of this variation. -/
theorem arithmetic_special_divisor_of_curves (hb : B.M.StableOverAlgebraics)
    (h : ∀ (A : ModelObj) (ha : A.M.StableOverAlgebraics) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f), sdim (whole A.X) = 1 →
      (∀ σ u, f (ha.act σ u) = hb.act σ (f u)) → Injective f →
      ∀ x, point x ∈ (V.pullback hf).data.special →
        (V.pullback hf).pointOrbitRank x < (V.pullback hf).data.a (whole A.X) →
        Chow.DefinedOverAlgebraics A.M.chow {x})
    (hY : Y ∈ V.data.special) (hd : sdim Y + 1 = sdim (whole B.X)) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  obtain ⟨A,ha,f,hf,x,hc,he,hi,hx,hsp,hr⟩ := V.exists_arithmetic_curve_drop_avoiding hb hY hd
    isClosed_empty (fun hh => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp hh))
  have ht := (ha.singleton_iff_algebraicPoint x).mp (h A ha f hf hc he hi x hsp hr)
  rw [← V.pathSpecial_eq_smooth B.smooth] at hY
  refine (V.pathSpecial_defined_iff_arithmetic_point hb hY).mpr ⟨f x,hx.1,?_⟩
  apply hb.defined_of_mapsTo isClosed_singleton
  rintro σ _ rfl
  rw [← he,ha.act_of_algebraicPoint σ ht]
  exact mem_singleton _

end
end ZilberPink.Coordinates.Variation
