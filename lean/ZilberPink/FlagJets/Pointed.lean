import ZilberPink.FlagJets.Graph
import ZilberPink.FlagJets.Generic

/-!
# One pointed curve for bounded-rank variations on a smooth base

## Detecting linear filtration tests in local coordinates

For any one finite-dimensional space of analytic germs, all
sufficiently high arc orders detect vanishing of the whole germ.
Here the lower bound can depend on the germs and on the center.
-/

namespace ZilberPink.Coordinates.FlagJets

open Module Filter Set
open scoped Topology
noncomputable section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

theorem detect_linear (L : E →ₗ[ℂ] (Vec d → ℂ)) (ha : ∀ z, AnalyticAt ℂ (L z) 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z, (∀ᶠ t in 𝓝 0, L z (arc d n t) = 0) → ∀ᶠ u in 𝓝 0, L z u = 0 := by
  classical
  let W := Jets.vanishing L
  have hex : ∃ a : ℕ, ∃ k : ℕ, finrank ℂ (W k) = a := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hw (j : ℕ) : W k ≤ W j := by
    rcases le_total j k with h | h
    · exact Jets.vanishing_antitone L h
    exact (Submodule.eq_of_le_of_finrank_le (Jets.vanishing_antitone L h)
      (hk.le.trans (Nat.find_min' hex ⟨j, rfl⟩))).ge
  filter_upwards [eventually_ge_atTop k] with n hn z hz
  have he : L z ∘ arc d n =ᶠ[𝓝 0] (fun _ => 0) := hz
  have ht : z ∈ W k := by
    apply (Jets.vanishing_iff_lines (ha z)).mpr
    intro j hj v
    rw [line_eq (ha z) v (hj.le.trans hn)]
    simp [he.iteratedDeriv_eq]
  apply OrbitDescent.Jet.germ_of_directions (ha z)
  intro v _
  apply Fuchsian.FilteredLine.DifferentialTests.germ_zero (OrbitDescent.Jet.along_analytic (ha z) v)
  exact fun j => (Jets.vanishing_iff_lines (ha z)).mp (hw (j + 1) ht) j (Nat.lt_succ_self j) v

variable {r : ℕ} {B : ModelObj} {x : B.X}

theorem detect_parabolic (V : Variation B.M r) (L : B.M.LocalPlot univ x d) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Mat r,
      (∀ᶠ t in 𝓝 0, A ∈ parabolicSpace V.label (V.H x (L.g (arc d n t)))) →
      B.M.Near x (fun y => A ∈ parabolicSpace V.label (V.H x y)) := by
  have h₀ : L.g 0 ∈ V.patch x := by rw [L.center]; exact V.covers x
  obtain ⟨S, hS⟩ := V.transversality _ _ L.g L.plot
    (L.plot.eventually_of_near (V.openPatch _ _ h₀))
  let T (i j : Fin r) : Mat r →ₗ[ℂ] (Vec d → ℂ) :=
    { toFun := fun A u => ((S u)⁻¹ * A * S u) i j
      map_add' := by intros; ext; simp only [mul_add, add_mul, Matrix.add_apply, Pi.add_apply]
      map_smul' := by intros; ext; simp only [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply,
        Pi.smul_apply, RingHom.id_apply] }

  have ha (i j : Fin r) (A : Mat r) : AnalyticAt ℂ (T i j A) 0 := by
    change AnalyticAt ℂ (fun u => ((S u)⁻¹ * A * S u) i j) 0
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (Finset.analyticAt_fun_sum _ fun l _ =>
      (analytic_inverse_frame hS.analytic hS.flags.self_of_nhds.1 i l).mul analyticAt_const).mul (hS.analytic k j)
  have he : ∀ᶠ u in 𝓝 0, parabolicSpace V.label (V.H x (L.g u)) = OrbitLoss.filtrationSpace V.label (S u) 0 :=
    hS.flags.mono fun _ hu => (parabolicSpace_eq_of_step_eq hu.2).symm.trans
      (OrbitLoss.filtrationSpace_zero V.label hu.1).symm
  have hm := eventually_all.mpr fun i => eventually_all.mpr fun j => detect_linear (T i j) (ha i j)
  filter_upwards [hm] with n hn A hA
  have hv (i j : Fin r) : ∀ᶠ u in 𝓝 0, V.label i + 0 < V.label j → T i j A u = 0 := by
    by_cases h : V.label i + 0 < V.label j
    · have hi : ∀ᶠ t in 𝓝 0, T i j A (arc d n t) = 0 := by
        filter_upwards [hA, (arc_tendsto d n).eventually he] with t ht heq
        rw [heq] at ht
        exact ht i j h
      exact (hn i j A hi).mono fun _ hu _ => hu
    exact .of_forall fun _ h' => (h h').elim
  apply L.near_of_eventually
  filter_upwards [he, eventually_all.mpr fun i => eventually_all.mpr (hv i)] with u hu h
  rw [hu]
  exact h

end
end ZilberPink.Coordinates.FlagJets

/-!
## Detecting bounded-rank systems at a prescribed point

The lower bound for the order in a general smooth plot may depend
on the point. Deligne finiteness lets us make it independent of
the variation at bounded rank. Equivalent local systems can have
different filtrations, so we transfer equality of monodromy Lie
algebras before recovering equality of the marked generic groups.
-/

namespace ZilberPink.Coordinates.FlagJets

open Filter Set
open scoped Topology
noncomputable section
variable {B A : ModelObj} {d r : ℕ} {x : B.X} (L : B.M.LocalPlot univ x d) {f : A.X → B.X}

private def Follows (n : ℕ) (f : A.X → B.X) (c : A.X) : Prop :=
  f c = x ∧ ∀ {Q : B.X → Prop}, A.M.Near c (fun t => Q (f t)) → ∀ᶠ t in 𝓝 0, Q (L.g (arc d n t))

variable (V : Variation B.M r)

private theorem eventually_generic : ∀ᶠ n : ℕ in atTop,
    ∀ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (c : A.X),
      Follows (A := A) L n f c → (V.pullback hf).genericGroup c = V.genericGroup x := by
  filter_upwards [detect_parabolic V.endomorphisms L] with n hn A f hf c h
  let W := V.pullback hf
  apply Subset.antisymm
  · rw [← h.1]
    exact V.pullback_genericGroup_le hf c
  have ht {Q : B.X → Prop} (hq : B.M.Near x Q) : ∀ᶠ t in 𝓝 0, Q (L.g (arc d n t)) :=
    (arc_tendsto d n).eventually (L.plot.eventually_of_near (L.center.symm ▸ hq))
  apply (genericGroup_iff_curve V x (g := fun t => L.g (arc d n t))
    (by simp only [arc_zero, L.center]) ht hn (W.rational_genericGroup A.smooth c)).mpr
  have hu := (W.exists_genericGroup_near A.smooth (W.openPatch c c (W.covers c))).1
  unfold Variation.GroupGerm at hu
  refine h.2 (Q := fun y => V.markedGroup x y ⊆ W.genericGroup c) (hu.mono fun t h' => ?_)
  rw [← h.1]
  exact (h' (mem_univ t)).2

private def FullImage (hf : A.M.RegularInCharts B.M f) (c : A.X) : Prop :=
  lieSpace ((V.pullback hf).rational_algebraicMonodromy c) = lieSpace (V.rational_algebraicMonodromy (f c))

private theorem eventually_full : ∀ᶠ n : ℕ in atTop,
    ∀ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (c : A.X),
      Follows (A := A) L n f c → FullImage V hf c := by
  filter_upwards [eventually_generic L (V.frozenPair x)] with n hn A f hf c h
  apply V.monodromy_eq_of_frozenPair hf c
  rw [h.1]
  exact hn A f hf c h

private theorem FullImage.transfer (hf : A.M.RegularInCharts B.M f) (c : A.X)
    {W : Variation B.M r} (hw : FullImage W hf c) (he : Nonempty (V.RationalTransportIso W)) :
    FullImage V hf c := by
  have ht := (V.loop_trace_iff_rationalTransportIso W (f c) B.smooth).mpr he
  obtain ⟨F, hF⟩ := W.exists_loopMap_of_trace V (f c) B.smooth fun γ => (ht γ).symm
  have hg : (W.pullback hf).LoopMap (V.pullback hf) c F := by
    intro γ
    rw [W.pullback_transportChange hf, V.pullback_transportChange hf]
    exact hF (hf.onPath γ)
  unfold FullImage at *
  rw [← hg.map_lie, hw, hF.map_lie]

private theorem FullImage.generic (hf : A.M.RegularInCharts B.M f) (c : A.X)
    (he : FullImage V hf c) : (V.pullback hf).genericGroup c = V.genericGroup (f c) := by
  letI := A.M.pathConnected_points
  let W := V.pullback hf
  have ha := V.domain_pullback_eq_of_monodromy_lie hf he
  have hs := V.pullback_ranks hf B.smooth (whole A.X)
  have h := V.group_eq_of_domain_eq_smooth B.smooth (le_whole _) (hs.2.symm.trans ha)
  obtain ⟨u, _, hu⟩ := (W.group_isGreatest (whole A.X)).1
  have hv : V.dimPointLie (f u) = V.data.g (whole B.X) := hu.trans (hs.1.trans h)
  let γ := PathConnectedSpace.somePath (A.M.point u) (A.M.point c)
  rw [W.genericGroup_eq_transport A.smooth hu γ, V.genericGroup_eq_transport B.smooth hv (hf.onPath γ),
    V.pullback_transportChange hf γ]
  rfl

/-- This order works for every rank up to the cutoff, and every
regular map that lifts the indicated arc near the marked point. -/
theorem eventually_preserves (R : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (c : A.X), f c = x →
      (∀ {Q : B.X → Prop}, A.M.Near c (fun y => Q (f y)) → ∀ᶠ t in 𝓝 0, Q (L.g (arc d n t))) →
      ∀ (r : ℕ), r ≤ R → ∀ V : Variation B.M r,
        (V.pullback hf).genericGroup c = V.genericGroup x ∧
        (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) ∧
        lieSpace ((V.pullback hf).rational_algebraicMonodromy c) = lieSpace (V.rational_algebraicMonodromy x) := by
  classical
  choose S hS using fun s : Fin (R + 1) => B.M.finite_rational_systems B.smooth s.val
  have ht := eventually_all.mpr fun s : Fin (R + 1) =>
    eventually_all.mpr fun W : ↥(S s) => eventually_full L W.val
  filter_upwards [ht] with n hn A f hf c he hl r hr V
  let s : Fin (R + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  obtain ⟨W, hW, h⟩ := hS s V
  have hv := FullImage.transfer V hf c (hn s ⟨W, hW⟩ A f hf c ⟨he, hl⟩) h
  rw [← he]
  exact ⟨FullImage.generic V hf c hv, V.domain_pullback_eq_of_monodromy_lie hf hv, hv⟩

/-- One pointed smooth irreducible curve works for all integral
variations of rank at most R. For an arithmetic base and center,
the curve and mark are arithmetic and the map is equivariant. -/
theorem exists_curve (B : ModelObj) (x : B.X) (R : ℕ) :
    ∃ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (c : A.X),
      sdim (whole A.X) = 1 ∧ f c = x ∧ (0 < sdim (whole B.X) → ∃ y, f y ≠ x) ∧
      (∀ (hb : B.M.StableOverAlgebraics), Chow.DefinedOverAlgebraics B.M.chow {x} →
        ∃ ha : A.M.StableOverAlgebraics, Chow.DefinedOverAlgebraics A.M.chow {c} ∧
          ∀ σ y, f (ha.act σ y) = hb.act σ (f y)) ∧
      ∀ (r : ℕ), r ≤ R → ∀ V : Variation B.M r,
        (V.pullback hf).genericGroup c = V.genericGroup x ∧
        (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X) ∧
        lieSpace ((V.pullback hf).rational_algebraicMonodromy c) = lieSpace (V.rational_algebraicMonodromy x) := by
  obtain ⟨P⟩ := exists_coordinatePlot B x
  obtain ⟨n, hn⟩ := (eventually_preserves P.toLocalPlot R).exists
  obtain ⟨C⟩ := P.exists_graphCurve n
  refine ⟨C.A, C.f, C.regular, C.c, C.dim, C.center, ?_, C.arithmetic, ?_⟩
  · intro h
    apply C.nonconstant
    unfold sdim at h
    omega
  exact hn C.A C.f C.regular C.c C.center C.lift

end
end ZilberPink.Coordinates.FlagJets
