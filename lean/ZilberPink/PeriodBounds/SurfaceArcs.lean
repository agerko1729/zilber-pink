import ZilberPink.PeriodBounds.Compact
import ZilberPink.PeriodBounds.JointGraph
import ZilberPink.RankOneCurve

/-!
# Lift a rank-one image to a source arc

Any analytic arc on which the map varies covers the image germ.
The derivative of the map at the center may vanish.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Module Set
open scoped Topology
open private exists_varying_line from ZilberPink.RankOneCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {d : ℕ} {f : Vec d → E}

theorem image_le_arc (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1)
    {b : ℂ → Vec d} (hb : AnalyticAt ℂ b 0) (h₀ : b 0 = 0)
    (hn : ∃ᶠ z in 𝓝 0, f (b z) ≠ f 0) : map f (𝓝 0) ≤ map (f ∘ b) (𝓝 0) := by
  have ht : Tendsto b (𝓝 0) (𝓝 0) := h₀ ▸ hb.continuousAt.tendsto
  obtain ⟨c, hc, hc₀, _, hm⟩ := exists_curve_of_rank_le_one hf hr (ht.frequently hn)
  have ha := hf.comp_of_eq hb h₀
  have ha₀ : (f ∘ b) 0 = f 0 := congrArg f h₀
  obtain ⟨S, ⟨P, hP, he⟩, hS⟩ := exists_zerosAt_of_curve ha (ha₀.symm ▸ hn)
  have hl : map (f ∘ b) (𝓝 0) ≤ map c (𝓝 0) := by rw [hm, ← map_map]; exact map_mono ht
  have hz : ∃ᶠ t in 𝓝[≠] (0 : ℂ), c t ∈ S := by
    by_contra! hh
    have hk : {y | y ∈ S → y = f 0} ∈ map c (𝓝 0) := by
      change ∀ᶠ t in 𝓝 0, c t ∈ S → c t = f 0
      filter_upwards [eventually_nhdsWithin_iff.mp hh] with t h hy
      by_cases ht : t = 0
      · rwa [ht]
      exact (h ht hy).elim
    have hj : S ∈ map (f ∘ b) (𝓝 0) := hS ▸ self_mem_nhdsWithin
    have hk' : ∀ᶠ t in 𝓝 0, f (b t) ∈ S → f (b t) = f 0 := hl hk
    obtain ⟨_, hn, hk, hj⟩ := (hn.and_eventually (hk'.and hj)).exists
    exact hn (hk hj)
  rw [← hm, ← hS, ha₀, ← hc₀]
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousAt, ?_⟩
  rw [ha₀, ← hc₀] at hP he
  have hq := hc.continuousAt.eventually he
  have hp (p : E → ℂ) (h : p ∈ P) : ∀ᶠ t in 𝓝 0, p (c t) = 0 := by
    rcases ((hP p h).comp hc).eventually_eq_zero_or_eventually_ne_zero with hh | hh
    · exact hh
    obtain ⟨t, ht, ht', hn⟩ := (hz.and_eventually ((hq.filter_mono nhdsWithin_le_nhds).and hh)).exists
    exact (hn (ht'.mp ht p h)).elim
  exact (hq.and ((eventually_all_finset P).mpr hp)).mono fun _ h => h.1.mpr h.2

theorem exists_covering_arc (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1)
    (hn : ¬ ∀ᶠ t in 𝓝 0, f t = f 0) :
    ∃ b : ℂ → Vec d, AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧ (∃ᶠ z in 𝓝 0, f (b z) ≠ f 0) ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 0, f t ∈ (f ∘ b) '' U := by
  obtain ⟨v, hv⟩ := exists_varying_line hf (not_eventually.mp hn)
  let b := fun z : ℂ => z • v
  have hb : AnalyticAt ℂ b 0 := analyticAt_id.smul analyticAt_const
  have h₀ : b 0 = 0 := zero_smul _ _
  refine ⟨b, hb, h₀, hv, fun U hU => ?_⟩
  exact image_le_arc hf hr hb h₀ hv (image_mem_map hU)

end ZilberPink.ComplexGerms

/-!
## Reducing a surface family of projectors to analytic arcs

Track an ultrafilter of represented points and projectors together.
If the base projection moves, its joint sample has rank at most one.
The image of one analytic arc covers the image germ even at a
critical center.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Filter EndHodge Set
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}

def AlongArc (B : ModelObj) (r : ℕ) (H : Ultrafilter (B.M.Points × Mat (r*r))) : Prop :=
  ∃ f : ℂ → B.M.Points × Mat (r*r), AnalyticAt ℂ (Prod.snd ∘ f) 0 ∧
    ∀ U ∈ 𝓝 (0 : ℂ), f '' U ∈ (H : Filter (B.M.Points × Mat (r*r)))

theorem DimAtMost.precomp {I J : Type} {a : I → J} {l : Filter I} {l' : Filter J} {n d : ℕ}
    {f : J → Vec n} (h : DimAtMost l' f d) (ht : Tendsto a l l') : DimAtMost l (f ∘ a) d := by
  obtain ⟨U, hU, b, hb⟩ := h
  refine ⟨a ⁻¹' U, ht hU, b, fun s hs => ?_⟩
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := hb s hs
  exact ⟨p, h₁, h₂, h₃, fun t => h₄ ⟨a t, t.property⟩⟩

private theorem model_arc {C : ModelObj} {d : ℕ} {k : Vec d → C.X} (hk : C.M.Plot k)
    (hne : ¬ ∀ᶠ t in 𝓝 0, k t = k 0)
    (hr : ∀ j, C.M.rep (k 0) j ≠ 0 →
      ∀ᶠ t in 𝓝 0, Module.finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) t).toLinearMap.range < 2) :
    ∃ b : ℂ → Vec d, AnalyticAt ℂ b 0 ∧ b 0 = 0 ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 0, k t ∈ (k ∘ b) '' U := by
  obtain ⟨j, hj, hF⟩ := hk
  let F := C.M.chart j ∘ k
  have h : ¬ ∀ᶠ t in 𝓝 0, F t = F 0 := fun he => hne ((hj.and he).mono fun _ h =>
    C.M.eq_of_chart_eq h.1 hj.self_of_nhds h.2)
  obtain ⟨b, hb, hb0, _, hcover⟩ := ComplexGerms.exists_covering_arc hF
    ((hr j hj.self_of_nhds).mono fun _ h => Nat.le_of_lt_succ h) h
  refine ⟨b,hb,hb0,fun U hU => ?_⟩
  have ht : Tendsto b (𝓝 0) (𝓝 0) := hb0 ▸ hb.continuousAt.tendsto
  filter_upwards [hj, hcover _ (inter_mem hU (ht.eventually hj))] with t h₁ h₂
  obtain ⟨s, ⟨hs, hbs⟩, he⟩ := h₂
  exact ⟨s, hs, C.M.eq_of_chart_eq hbs h₁ he⟩

private theorem arc_on_filter {C : ModelObj} {e : ℕ} {k : Vec e → C.X}
    {p : C.X → B.X} {M : C.X → Mat (r*r)}
    {x : B.X} {H : Ultrafilter (B.M.Points × Mat (r*r))} {G : Ultrafilter (Vec e)}
    (hk : C.M.Plot k) (hM : AnalyticAt ℂ (M ∘ k) 0) (hx : p (k 0) = x)
    (hG : (G : Filter (Vec e)) ≤ 𝓝 0)
    (hmap : map (fun t => (B.M.point (p (k t)), M (k t))) (G : Filter _) = H)
    (hr : (¬ ∀ᶠ t in 𝓝 0, p (k t) = p (k 0)) → ∀ j, C.M.rep (k 0) j ≠ 0 →
      ∀ᶠ t in 𝓝 0, Module.finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) t).toLinearMap.range < 2) :
    (∀ᶠ z in (H : Filter (B.M.Points × Mat (r*r))), B.M.value z.1 = x) ∨ AlongArc B r H := by
  by_cases hc : ∀ᶠ t in 𝓝 0, p (k t) = p (k 0)
  · left
    rw [←hmap, eventually_map]
    exact (hc.filter_mono hG).mono fun _ h => h.trans hx
  right
  have hne : ¬ ∀ᶠ t in 𝓝 0, k t = k 0 := fun h => hc (h.mono fun _ he => congrArg p he)
  obtain ⟨b,hb,hb0,hcover⟩ := model_arc hk hne (hr hc)
  let a := fun y => (B.M.point (p y), M y)
  refine ⟨a ∘ k ∘ b, hM.comp_of_eq hb hb0, fun U hU => ?_⟩
  rw [← hmap, mem_map]
  apply hG
  filter_upwards [hcover U hU] with t h
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,congrArg a he⟩

open JointGraph in
theorem along_arc {x : B.X} {P₀ : Mat (r*r)} {H : Ultrafilter (B.M.Points × Mat (r*r))}
    (hH : (H : Filter (B.M.Points × Mat (r*r))) ≤ 𝓝 (B.M.point x, P₀))
    (ho : ∀ᶠ z in (H : Filter (B.M.Points × Mat (r*r))), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V x {z.2} (B.M.value z.1))
    (hdep : DimAtMost (H : Filter (B.M.Points × Mat (r*r))) (fun z => pack z.2) 2) :
    (∀ᶠ z in (H : Filter (B.M.Points × Mat (r*r))), B.M.value z.1 = x) ∨ AlongArc B r H := by
  obtain ⟨e,k,G,Z,hG,hmap,hx,_,hk,hz,hd,hf,hn⟩ := lift_sample V hH
  let a := fun t => (B.M.point (project (k t)), projector (k t))
  have ht : Tendsto a G H := hmap.le
  apply arc_on_filter (C := space B r) (p := project) (M := projector)
    hk ((regular_projector B r).analytic hk) hx hG hmap
  intro hc j hj
  have hopt : ∀ᶠ t in (G : Filter (Vec e)), point (project (k t)) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V x {projector (k t)} (project (k t)) := ht.eventually ho
  have hd' := DimAtMost.precomp hdep ht
  rw [← hx] at hn hopt
  exact rank_drop (V := V) (Y := Y) hk hz hG hd hf hn hopt hd' hc hj

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Polynomial dependence after a fixed linear change of coordinates -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter IncidenceCount AffineTest ArithmeticDerivation
noncomputable section

variable {m n : ℕ}

private def linearFamily (M : Matrix (Fin m) (Fin n) ℂ) : Family n m 0 where
  locus := {w | w ∘ Fin.natAdd n = M.mulVec (w ∘ Fin.castAdd m)}
  test := Test.tuple_eq (fun i => Expression.proj (Fin.natAdd n i)) (fun i =>
    Expression.sum fun j => (Expression.const (M i j)).mul (Expression.proj (Fin.castAdd m j)))
  constants := (finite_range (fun ij : Fin m × Fin n => M ij.1 ij.2)).toFinset
  bound w x hx := by
    have he : x = M.mulVec w := by
      simpa only [mem_setOf_eq, Function.comp_def, Fin.append_right, Fin.append_left] using hx
    subst x
    apply Nat.le_of_eq
    rw [Submodule.finrank_eq_zero]
    apply le_bot_iff.mp
    rintro _ ⟨δ,hδ,rfl⟩
    change δ ∘ M.mulVec w = 0
    funext i
    change δ (∑ j, M i j * w j) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have h₁ := hδ (M i j) (.inl ((finite_range (fun ij : Fin m × Fin n => M ij.1 ij.2)).mem_toFinset.mpr
      ⟨(i,j), rfl⟩))
    have h₂ := hδ (w j) (.inr (mem_range_self j))
    simp [δ.leibniz, h₁, h₂]

theorem DimAtMost.linearMap {I : Type} {l : Filter I} {f : I → Vec n} {d : ℕ}
    (h : DimAtMost l f d) (A : Vec n →ₗ[ℂ] Vec m) : DimAtMost l (A ∘ f) d := by
  obtain ⟨U, hU, b, hb⟩ := h
  let F := linearFamily (LinearMap.toMatrix' A)
  have he (t : U) : Fin.append (f t) (A (f t)) ∈ F.locus := by
    simp only [F, linearFamily, mem_setOf_eq, Function.comp_def, Fin.append_left,
      Fin.append_right, LinearMap.toMatrix'_mulVec]
  obtain ⟨k, hk⟩ := family_dependence F hb he
  exact ⟨U, hU, k, hk⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Samples in a fixed marking through the limit point -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {x i : B.X} {P₀ : Mat (r*r)} {H : Ultrafilter (B.M.Points × Mat (r*r))}

local notation "Ω" => B.M.Points × Mat (r*r)

private def mark (J : RationalChange (r*r)) (z : B.M.Points × Mat (r*r)) :=
  (z.1, J.act z.2)

/-- Near the center the transition is constant. Thus one linear change
of coordinates suffices for the entire germ of the sample. -/
private theorem mark_sample {d : ℕ} (hx : x ∈ V.patch i)
    (hH : (H : Filter Ω) ≤ 𝓝 (B.M.point x, P₀))
    (ho : ∀ᶠ z in (H : Filter Ω), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V i {z.2} (B.M.value z.1))
    (hdep : DimAtMost (H : Filter Ω) (fun z => pack z.2) d) :
    ∃ J : RationalChange (r*r), let K := H.map (mark J)
      (K : Filter Ω) ≤ 𝓝 (B.M.point x, J.act P₀) ∧
      (∀ᶠ z in (K : Filter Ω), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
        Represents V x {z.2} (B.M.value z.1)) ∧
      DimAtMost (K : Filter Ω) (fun z => pack z.2) d := by
  let E := V.transition (V.covers x) hx
  let J := E.endChange
  let A := sandwich J.l J.v
  have hc : Continuous (mark (B := B) J) :=
    continuous_fst.prodMk (A.toContinuousLinearMap.continuous.comp continuous_snd)
  refine ⟨J, (hc.tendsto _).mono_left hH, ?_, ?_⟩
  · have hh := (V.openPatch _ _ (V.covers x)).and (V.locallyConstant _ _ _ (V.covers x) hx)
    have ht := (continuous_fst.tendsto _).mono_left hH
    have hr : B.M.Near x (fun y => ∀ P, Represents V i {P} y → Represents V x {J.act P} y) := by
      refine hh.mono fun y h P hP => hP.transport h.1 fun hi => ?_
      have he : V.transition h.1 hi = E :=
        RationalChange.eq_of_left_eq (congrArg (fun T => T.map (Int.castRingHom ℂ)) h.2)
      rw [he]
      exact mapsTo_singleton.mpr rfl
    change ∀ᶠ z in (H : Filter Ω), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V x {J.act z.2} (B.M.value z.1)
    filter_upwards [ho, ht.eventually ((B.M.eventually_point_iff x (fun z =>
      ∀ P, Represents V i {P} (B.M.value z) → Represents V x {J.act P} (B.M.value z))).mpr hr)] with z hz he
    exact ⟨hz.1, he _ hz.2⟩
  let e := unpackEquiv (r*r)
  let L := e.symm.toLinearMap.comp (A.comp e.toLinearMap)
  have he (P : Mat (r*r)) : L (pack P) = pack (J.act P) := by
    change pack (J.act (unpack (pack P))) = _
    rw [unpack_pack]
  obtain ⟨U, hU, b, hb⟩ := hdep.linearMap L
  refine ⟨mark J '' U, image_mem_map hU, b, fun s hs => ?_⟩
  obtain ⟨p, h₁, h₂, h₃, h₄⟩ := hb s hs
  refine ⟨p, h₁, h₂, h₃, ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  change MvPolynomial.eval (pack (J.act z.2)) p = 0
  rw [← he]
  exact h₄ ⟨z,hz⟩

/-- Surface samples in a chart need not be centered at the marking point. -/
theorem along_arc_marked (hx : x ∈ V.patch i) (hH : (H : Filter Ω) ≤ 𝓝 (B.M.point x, P₀))
    (ho : ∀ᶠ z in (H : Filter Ω), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V i {z.2} (B.M.value z.1))
    (hdep : DimAtMost (H : Filter Ω) (fun z => pack z.2) 2) :
    (∀ᶠ z in (H : Filter Ω), B.M.value z.1 = x) ∨ AlongArc B r H := by
  obtain ⟨J, hK, ho, hd⟩ := mark_sample hx hH ho hdep
  rcases along_arc hK ho hd with h | ⟨f, ha, hf⟩
  · exact .inl h
  right
  let A := (sandwich J.reverse.l J.reverse.v).toContinuousLinearMap
  refine ⟨mark J.reverse ∘ f, (A.analyticAt _).comp ha, fun U hU => ?_⟩
  have hh : mark J ⁻¹' (f '' U) ∈ (H : Filter Ω) := hf U hU
  filter_upwards [hh] with z hz
  obtain ⟨t, ht, he⟩ := hz
  exact ⟨t, ht, by simp only [Function.comp_apply, he, mark, RationalChange.reverse_act]⟩

/-- For a curve of projectors only the stationary alternative survives. -/
theorem finite_marked (hx : x ∈ V.patch i) (hH : (H : Filter Ω) ≤ 𝓝 (B.M.point x, P₀))
    (ho : ∀ᶠ z in (H : Filter Ω), point (B.M.value z.1) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V i {z.2} (B.M.value z.1))
    (hdep : DimAtMost (H : Filter Ω) (fun z => pack z.2) 1) :
    ∀ᶠ z in (H : Filter Ω), B.M.value z.1 = x := by
  obtain ⟨J, hK, ho, U, hU, b, hb⟩ := mark_sample hx hH ho hdep
  have hD : CurveParameters (Prod.snd '' U) := by
    refine ⟨b, fun s hs => ?_⟩
    obtain ⟨p, h₁, h₂, h₃, h₄⟩ := hb s hs
    refine ⟨p, h₁, h₂, h₃, ?_⟩
    rintro ⟨_, z, hz, rfl⟩
    exact h₄ ⟨z,hz⟩
  have ht := (continuous_fst.tendsto _).mono_left hK
  have hh := local_finite (V := V) (Y := Y) x hD
  change ∀ᶠ z in (H.map (mark J) : Filter Ω), B.M.value z.1 = x
  filter_upwards [ho, hU, ht.eventually ((B.M.eventually_point_iff x (fun z =>
    point (B.M.value z) ∈ optima V.data.e (inside (Y : Set B.X)) →
      Represents V x (Prod.snd '' U) (B.M.value z) → B.M.value z = x)).mpr hh)] with z hz hu he
  obtain ⟨hi, P, rfl, hP⟩ := hz.2
  exact he hz.1 ⟨hi, _, mem_image_of_mem Prod.snd hu, hP⟩

end
end ZilberPink.Coordinates.HorizontalDimension
