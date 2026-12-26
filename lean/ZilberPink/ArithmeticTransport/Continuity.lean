import ZilberPink.AffineLoopPieces
import ZilberPink.ArithmeticTransport.Labels
import ZilberPink.CharacterLoopDrift
import ZilberPink.CharacterPull
import ZilberPink.FamilyComparison.Covers
import ZilberPink.PrescribedPunctures
import ZilberPink.TraceCorrespondence.Components

/-!
# Two continuity arguments for labeled covers

Monodromy is continuous as an element of the covering of labels.
A field map need only preserve local path components in a constructible target.
-/

namespace ZilberPink.Energy.Characters.Family
open Set Filter unitInterval
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q) {x : B}

/-- Translating the loop with the mark works on a neighborhood depending on the loop. -/
theorem local_moving_loop (g : (D.X x).G) :
    ∃ U ∈ 𝓝 x, ∃ α : ∀ y : U, D.Loop y.val,
      Continuous (fun p : I × U => (α p.2 p.1).val) ∧
      ∀ (y : U) h, ((D.chart x).e y.val h).loops g = .fromPath (.mk (α y)) := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  let f (y : B) (t : I) := (γ t).val - (D.X x).w.val + (D.X y).w.val
  have hc : Continuous (fun p : B × I => f p.1 p.2) :=
    (((continuous_subtype_val.comp γ.continuous).comp continuous_snd).sub continuous_const).add
      (D.basepoint.comp continuous_fst)
  have hw (i : Fin q) : ∀ᶠ y in 𝓝 x, ∀ t : I,
      ‖f y t - D.branch x y i - ((γ t).val - D.sites x i)‖ < (1/2 : ℝ)*‖(γ t).val - D.sites x i‖ := by
    let a (p : B × I) := f p.1 p.2 - D.branch x p.1 i
    let b (p : B × I) := (γ p.2).val - D.sites x i
    have hb : Continuous b := ((continuous_subtype_val.comp γ.continuous).comp continuous_snd).sub continuous_const
    have hi : D.sites x i ∈ ((D.X x).P : Set ℂ) := by rw [← D.cover]; exact mem_range_self _
    have ht : ∀ᶠ y in 𝓝 x, ∀ t ∈ (univ : Set I), ‖a (y, t)-b (y, t)‖ < (1/2 : ℝ)*‖b (y, t)‖ := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      have ha : ContinuousAt a (x, t) := hc.continuousAt.sub
        ((continuousAt_pi.mp (D.local_branch x).self_of_nhds.1 i).comp_of_eq continuous_fst.continuousAt rfl)
      refine (ha.sub hb.continuousAt).norm.eventually_lt (continuousAt_const.mul hb.continuousAt.norm) ?_
      have he : a (x, t) = b (x, t) := by simp [a, b, f, D.center]
      change ‖a (x, t)-b (x, t)‖ < (1/2 : ℝ)*‖b (x, t)‖
      rw [he, sub_self, norm_zero]
      exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => (γ t).property (h.symm ▸ hi)))
    exact ht.mono fun _ h t => h t (mem_univ _)
  let C := D.chart x
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp ((C.opened.eventually_mem C.mem).and (eventually_all.mpr hw))
  have hm (y : U) (t : I) : f y t ∉ (D.X y.val).P := by
    intro h
    obtain ⟨i, hi⟩ := show f y t ∈ range (D.branch x y.val) by rw [C.cover _ (hU y.property).1]; exact h
    have hk := (hU y.property).2 i t
    rw [hi, sub_self, zero_sub, norm_neg] at hk
    linarith only [hk, norm_nonneg ((γ t).val - D.sites x i)]
  let α (y : U) : D.Loop y.val :=
    { toFun := fun t => ⟨f y t, hm y t⟩
      continuous_toFun := (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (by simp [f])
      target' := Subtype.ext (by simp [f]) }
  refine ⟨U, ho.mem_nhds hx, α, hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst), ?_⟩
  intro y h
  rw [← hγ, Change.loops_apply]
  apply Path.Homotopic.Quotient.eq.mpr
  apply Change.homotopic_of_drift _ _ _ (C.isSmall _ h)
  intro z hz t
  obtain ⟨i, rfl⟩ := show z ∈ range (D.sites x) by rwa [D.cover]
  rw [C.values]
  exact ((hU y.property).2 i t).le

end
end ZilberPink.Energy.Characters.Family

namespace ZilberPink.RiemannCover.Moments
open Function Set unitInterval Coordinates
noncomputable section
variable {Y : Type} [TopologicalSpace Y] {n d m : ℕ} (L : Family (I × Y) d n m)

/-- Continuous starting positions force continuous end positions, even
if the paths of roots were chosen separately for each parameter. -/
theorem Family.continuous_end (u : Y → C(I, Vec n))
    (hu : ∀ y t, ((t, y), u y t) ∈ L.set) (hc : Continuous (fun y => u y 0)) :
    Continuous (fun y => u y 1) := by
  let Z := {v : Data n m // Valid d v}
  let K : Family Z d n m := ⟨⟨Subtype.val, continuous_subtype_val⟩, Subtype.property⟩
  let H : C(I × Y, Z) := ⟨fun z => ⟨L.u z, L.valid z⟩, L.u.continuous.subtype_mk _⟩
  let A : C(Y, K.Total) := ⟨fun y => ⟨(H (0, y), u y 0), hu y 0⟩, by fun_prop⟩
  let W := K.cover.liftHomotopy H A (fun _ => rfl)
  have wp z : K.proj (W z) = H z := congrFun (K.cover.liftHomotopy_lifts H A (fun _ => rfl)) z
  have he (y) : K.v (W (1, y)) = u y 1 := by
    let z : C(I, K.Total) := ⟨fun t => ⟨(H (t, y), u y t), hu y t⟩, by fun_prop⟩
    have hh := K.cover.eq_of_comp_eq (W.continuous.comp (continuous_id.prodMk continuous_const)) z.continuous
      (funext fun t => wp (t, y)) 0 (K.cover.liftHomotopy_zero H A (fun _ => rfl) y)
    exact congrArg K.v (congrFun hh 1)
  simp_rw [← he]
  exact (continuous_snd.comp continuous_subtype_val).comp (W.continuous.comp (continuous_const.prodMk continuous_id))

end
end ZilberPink.RiemannCover.Moments

/-!
## Continuity of labeled monodromy

Continuous coefficients and labels suffice, even if the models for separate
fibers are chosen independently. Lift each transported generator and compare
the final root with the finitely many labeled roots over the mark
-/

namespace ZilberPink.Energy.Characters.Family
open Function Set Filter unitInterval RiemannCover Coordinates
open scoped Topology
noncomputable section
variable {B Y ι : Type} [TopologicalSpace B] [TopologicalSpace Y] [Finite ι]
    {q d n m : ℕ} (D : Family B q)

section
variable (a : ∀ y, Moments.Base d n m (D.X y).P) (M : ∀ y, Model (D.X y).P n)
    (L : ∀ y, ι ≃ (M y).layer (D.X y).w)
    (ha : Continuous fun y => (a y).val) (hM : ∀ y, range (M y).F.pos = Moments.locus (a y))
    (hL : ∀ i, Continuous fun y => (M y).F.v ((L y) i).val)
include ha hM hL

private theorem locally_constant_read {U : Set B} (α : ∀ y : U, D.Loop y.val)
    (hc : Continuous fun p : I × U => (α p.2 p.1).val) (i : ι) :
    IsLocallyConstant (fun y : U => (M y).read (L y) (.fromPath (.mk (α y))) i) := by
  let k (y : U) := (M y).read (L y) (.fromPath (.mk (α y))) i
  let f (y : U) (j : ι) := (M y).F.v ((L y) j).val
  have hf (j) : Continuous (fun y => f y j) := (hL j).comp continuous_subtype_val
  have hd (y) : Injective (f y) := fun j l h => (L y).injective (Subtype.ext
    ((M y).F.separates _ _ (((L y) j).property.trans ((L y) l).property.symm) h))
  let T : Moments.Family (I × U) d n m :=
    ⟨⟨fun p => ((a p.2).val,(α p.2 p.1).val),(ha.comp (continuous_subtype_val.comp continuous_snd)).prodMk hc⟩,
      fun p => (a p.2).property _ (α p.2 p.1).property⟩
  choose u hu h₀ h₁ using fun y : U => Moments.loop_roots (hM y) (α y) (L y i)
  have he (y) : u y 1 = f y (k y) := by
    unfold f k
    rw [Model.read_eq, h₁]
  have hk : Continuous (fun y => f y (k y)) := by
    simp_rw [← he]
    exact T.continuous_end u hu (by simp_rw [h₀]; exact hf i)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have ht (j) : ∀ᶠ y in 𝓝 x, k y = j → k x = j := by
    by_cases hx : k x = j
    · exact Eventually.of_forall fun _ _ => hx
    have hh := (isOpen_ne_fun hk (hf j)).eventually_mem ((hd x).ne hx)
    exact hh.mono fun y h hy => (h (congrArg (f y) hy)).elim
  exact (eventually_all.mpr ht).mono fun y h => (h (k y) rfl).symm

private theorem eventually_read (x : B) (g : (D.X x).G) :
    ∀ᶠ y in 𝓝 x, ∀ h, (M y).read (L y) (((D.chart x).e y h).loops g) = (M x).read (L x) g := by
  obtain ⟨U, hU, α, hα, he⟩ := D.local_moving_loop g
  let z : U := ⟨x, mem_of_mem_nhds hU⟩
  have hh : g = .fromPath (.mk (α z)) := by
    simpa only [z,(D.chart x).self, Change.loops_refl, MulEquiv.refl_apply] using he z (D.chart x).mem
  have ht : ∀ᶠ y : U in 𝓝 z, (M y).read (L y) (.fromPath (.mk (α y))) = (M x).read (L x) g := by
    rw [hh]
    filter_upwards [eventually_all.mpr (fun i => (locally_constant_read D a M L ha hM hL α hα i).eventually_eq z)] with y hy
    exact funext hy
  rw [nhds_subtype_eq_comap] at ht
  obtain ⟨V, hV, h⟩ := mem_comap.mp ht
  filter_upwards [hU, hV] with y hy hv k
  rw [he ⟨y, hy⟩ k]
  exact h (a := ⟨y, hy⟩) hv

private theorem continuous_read_base :
    Continuous (fun y => (⟨y,(M y).read (L y)⟩ : (D.sheets (ι → ι)).Total)) := by
  let ρ (y : B) : (D.X y).G →* Equiv.Perm ι :=
    (L y).symm.permCongrHom.toMonoidHom.comp ((M y).permutes (D.X y).w)
  apply continuous_def.mpr
  intro S hS
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨T, hT, ht⟩ := Group.fg_iff.mp (PathCover.punctured_fg _ (D.X x).w)
  have hr := ht.eventually_all.mpr (fun g _ => eventually_read D a M L ha hM hL x g)
  filter_upwards [hS _ hx, (D.chart x).opened.eventually_mem (D.chart x).mem, hr] with y hy k he
  let e := ((D.chart x).e y k).loops
  have hm : (ρ y).comp e.toMonoidHom = ρ x := by
    refine MonoidHom.eq_of_eqOn_dense hT fun g hg => Equiv.ext fun i => ?_
    exact congrFun (he g hg k) i
  have hv : (M y).read (L y) = (D.sheets (ι → ι)).tr x y k ((M x).read (L x)) := by
    funext g i
    change ρ y g i = ρ x (e.symm g) i
    rw [←hm]
    exact congrArg (fun a => ρ y a i) (e.apply_symm_apply g).symm
  change (⟨y,(M y).read (L y)⟩ : (D.sheets (ι → ι)).Total) ∈ S
  rw [hv]
  exact hy k
end

theorem continuous_read (p : C(Y, B)) (a : ∀ y, Moments.Base d n m (D.X (p y)).P)
    (M : ∀ y, Model (D.X (p y)).P n) (L : ∀ y, ι ≃ (M y).layer (D.X (p y)).w)
    (ha : Continuous fun y => (a y).val) (hM : ∀ y, range (M y).F.pos = Moments.locus (a y))
    (hL : ∀ i, Continuous fun y => (M y).F.v ((L y) i).val) :
    Continuous (fun y => (⟨p y,(M y).read (L y)⟩ : (D.sheets (ι → ι)).Total)) :=
  (D.continuous_forward p).comp (continuous_read_base (D.pull p) a M L ha hM hL)

end
end ZilberPink.Energy.Characters.Family

/-!
## Paths in constructible sets after conjugating the coordinates

A point of a constructible set can be joined inside the set to any point
of any locally closed irreducible piece whose Zariski closure contains it.
This gives a Zariski neighborhood on which classical path components agree
-/

namespace ZilberPink.Coordinates.ModelObj
open Set Filter
open scoped Topology
noncomputable section
variable {A : ModelObj} {U S : Set A.X} {x y : A.X}

theorem SmoothImage.joined_closure (h : A.SmoothImage U) (hs : U ⊆ S)
    (hx : x ∈ S) (hc : x ∈ closure U) (hy : y ∈ U) :
    JoinedIn (A.M.value ⁻¹' S) (A.M.point x) (A.M.point y) := by
  obtain ⟨⟨V, W, hV, hW, he⟩, B, f, hf, hr⟩ := h
  have hu : IsIrreducible U := by
    rw [← hr,← image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image f hf.continuous.continuousOn
  let Y : Subvariety A.X := ⟨closure U, hu.closure, isClosed_closure⟩
  have he' : (Y : Set A.X) \ Vᶜ = U := by
    rw [diff_compl]
    have hw : closure U ⊆ W := closure_minimal (he.subset.trans inter_subset_right) hW
    exact Subset.antisymm (fun _ h => he.symm ▸ ⟨h.2, hw h.1⟩)
      (fun _ h => ⟨subset_closure h,(he.subset h).1⟩)
  have hn : ¬ (Y : Set A.X) ⊆ Vᶜ := fun h => h (subset_closure hy) (he.subset hy).1
  obtain ⟨u, hc', h₀, hu'⟩ := A.M.exists_arc_diff hV.isClosed_compl hn hc
    (A.M.near_of_forall x (fun _ => trivial))
  have hm (s : ℝ) (hs : s ∈ Ioc 0 1) : u s ∈ U := he' ▸ (hu' s hs).2
  have hj : JoinedIn (A.M.value ⁻¹' S) (A.M.point x) (A.M.point (u 1)) := by
    refine JoinedIn.ofLine hc' (congrArg A.M.point h₀) rfl ?_
    rintro _ ⟨s, hs', rfl⟩
    rcases hs'.1.eq_or_lt with rfl | hp
    · change u 0 ∈ S
      rwa [h₀]
    exact hs (hm s ⟨hp, hs'.2⟩)
  have hp := A.M.isPathConnected_diff hV.isClosed_compl hn
  rw [he'] at hp
  exact hj.trans ((hp.joinedIn _ (hm 1 ⟨zero_lt_one, le_rfl⟩) _ hy).mono (preimage_mono hs))

theorem eventually_joined_of_pieces {R : Set (Set A.X)} (hr : R.Finite)
    (h : ∀ U ∈ R, A.SmoothImage U) (he : ⋃₀ R = S) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, y ∈ S → JoinedIn (A.M.value ⁻¹' S) (A.M.point x) (A.M.point y) := by
  have ht : ∀ᶠ y in 𝓝 x, ∀ U ∈ R, y ∈ U → x ∈ closure U := by
    refine hr.eventually_all.mpr fun U _ => ?_
    by_cases hu : x ∈ closure U
    · exact Eventually.of_forall fun _ _ => hu
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hu] with y hy hy'
    exact (hy (subset_closure hy')).elim
  filter_upwards [ht] with y hy hy'
  obtain ⟨U, hU, hm⟩ := he.symm.subset hy'
  exact (h U hU).joined_closure (he ▸ subset_sUnion_of_mem hU) hx (hy U hU hm) hm

end
end ZilberPink.Coordinates.ModelObj

namespace ZilberPink.AffineTest
open Set Function Filter Coordinates
open scoped Topology
open private Test.smooth_cover from ZilberPink.AffineLoopPieces
noncomputable section

private theorem Test.eventually_joined_fin {n : ℕ} {S : Set (Vec n)} (h : Test S)
    (σ : ℂ ≃+* ℂ) {x : Vec n} (hx : σ ∘ x ∈ S) :
    ∀ᶠ y in 𝓝 x, σ ∘ y ∈ S → JoinedIn S (σ ∘ x) (σ ∘ y) := by
  let M := Ambient.model (n+1)
  let f := fun v : Vec n => Ambient.embed (σ ∘ v)
  have hf : Continuous f := by
    apply M.continuous_conjugate_chart f (fun v => Fin.cons 1 v) (by fun_prop) σ 0
      (fun v => (Ambient.chart_embed _).1)
    intro v
    rw [(Ambient.chart_embed _).2]
    exact funext fun i => Fin.cases (map_one σ).symm (fun _ => rfl) i
  let g := fun z : M.Points => Fin.tail (M.chart 0 (M.value z))
  have hg (v : Vec n) : g (M.point (Ambient.embed v)) = v := by
    change Fin.tail (M.chart 0 (Ambient.embed v)) = v
    rw [(Ambient.chart_embed _).2, Fin.tail_cons]
  have hc : ContinuousOn g (M.value ⁻¹' (Ambient.embed '' S)) := by
    rintro z ⟨v, _, hv⟩
    have hj : M.rep (M.value z) 0 ≠ 0 := hv ▸ (Ambient.chart_embed v).1
    have hc : ContinuousAt g z := continuousAt_pi.mpr fun i : Fin n =>
      (continuous_apply i.succ).continuousAt.comp (M.continuousAt_chart hj)
    exact hc.continuousWithinAt
  obtain ⟨R, hr, hu, he⟩ := Test.smooth_cover h
  have hx' : f x ∈ Ambient.embed '' S := ⟨_, hx, rfl⟩
  have ht := ModelObj.eventually_joined_of_pieces hr hu he hx'
  filter_upwards [hf.continuousAt.eventually ht] with y hy hy'
  have hh := (hy ⟨_, hy', rfl⟩).map_continuousOn hc
  change JoinedIn _ (g (M.point (f x))) (g (M.point (f y))) at hh
  rw [hg, hg] at hh
  refine hh.mono ?_
  rintro _ ⟨z,⟨v, hv, he⟩, rfl⟩
  have hz : z = M.point (Ambient.embed v) := congrArg M.point he.symm
  rwa [hz, hg]

variable {J : Type} [Finite J] {S T : Set (J → ℂ)}

theorem Test.eventually_joined_map (h : Test S) (σ : ℂ ≃+* ℂ) {x : J → ℂ} (hx : σ ∘ x ∈ S) :
    ∀ᶠ y in 𝓝 x, σ ∘ y ∈ S → JoinedIn S (σ ∘ x) (σ ∘ y) := by
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let f : Vec (Fintype.card J) → J → ℂ := fun z => z ∘ e
  let g (z : J → ℂ) := z ∘ e.symm
  have hg : Continuous g := continuous_pi fun i => continuous_apply (e.symm i)
  have hf : Continuous f := continuous_pi fun i => continuous_apply (e i)
  have he (z) : f (σ ∘ g z) = σ ∘ z := funext fun i => congrArg (σ ∘ z) (e.symm_apply_apply i)
  have hs : Test (f ⁻¹' S) := h.preimage fun j => Expression.proj (e j)
  have ht := hs.eventually_joined_fin σ (show f (σ ∘ g x) ∈ S by rwa [he])
  filter_upwards [hg.continuousAt.eventually ht] with y hy hy'
  have hh := (hy (show f (σ ∘ g y) ∈ S by rwa [he])).map_continuousOn hf.continuousOn
  rw [he, he] at hh
  exact hh.mono (image_preimage_subset _ _)

/-- The source only needs to be preconnected. The new path can leave
the image of the source but stays inside the prescribed constructible target. -/
theorem Test.joined_map (h : Test S) (σ : ℂ ≃+* ℂ) (ht : IsPreconnected T)
    (hf : MapsTo (fun x => σ ∘ x) T S) {x y : J → ℂ} (hx : x ∈ T) (hy : y ∈ T) :
    JoinedIn S (σ ∘ x) (σ ∘ y) := by
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp ht
  let U := {z : T | JoinedIn S (σ ∘ x) (σ ∘ z.val)}
  have he (z : T) : ∀ᶠ w in 𝓝 z, w ∈ U ↔ z ∈ U := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (h.eventually_joined_map σ (hf z.property))] with w hw
    have hh := hw (hf w.property)
    exact ⟨fun h => h.trans hh.symm, fun h => h.trans hh⟩
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ h => h.mpr hz
  have hc : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ h => mt h.mp hz
  have hu := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc, ho⟩
    (show U.Nonempty from ⟨⟨x, hx⟩, JoinedIn.refl (hf hx)⟩)
  exact (show (⟨y, hy⟩ : T) ∈ U from hu.symm ▸ mem_univ _)

end
end ZilberPink.AffineTest
