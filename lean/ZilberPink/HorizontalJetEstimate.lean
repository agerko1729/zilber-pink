import ZilberPink.HorizontalJetDirections
import ZilberPink.HorizontalJetBounds
import ZilberPink.HorizontalJetTest
import ZilberPink.RationalJetRank

/-!
# Comparing source defects by jet codimensions

The differential of the connection supplies horizontal
directions of the required dimension. They reduce the
parameter count even on a representative off the graph.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


theorem HasRankJetTest.defect_le {D : V.ArithmeticPatch L}
    {Z : ℕ → Subvariety X} (hj : D.HasRankJetTest I u g y Z)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {k : ℕ} {W : ℕ → Matrix (Fin ν) (Fin k) ℂ} {s : Fin k → Fin n}
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k)
    (hW : Samples I u g (D.graph ∘ y) W)
    (hb : ∀ᶠ a in (I : Filter ℕ), ∃ B : M.ImmersedPlot (Z a) (y a) k,
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a) :
    ∃ z, ∃ P : D.Representative I u g y z, ∀ᶠ a in (I : Filter ℕ), V.data.e (P.B.Y a) ≤ V.data.e (Z a) := by
  obtain ⟨z,P,hj⟩ := hj
  have hplot : ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) k) := hb.mono fun _ h => ⟨h.choose⟩
  obtain ⟨B,hB,hb'⟩ := D.exists_marked_frames hs hy hplot hh
  simp only [frameValue_flagVariables] at hb'
  obtain ⟨F,hF⟩ := P.chartFlag_tests hM hu hy hB (fun a => V.data.a (Z a))
    (hb'.mono fun _ h => h.1) (hb'.mono fun _ h => h.2.1) (hb'.mono fun _ h => h.2.2)
  obtain ⟨t,ht,_,_,_,hm⟩ := P.chartFlag_domain hM hu hy hs
  refine ⟨z,P,?_⟩
  filter_upwards [hd,P.rank_at_chartFlag hM hu hy hs,P.corrected_directions hM hu hy hW hb,
    P.component_parameters hM hu hy,P.chart_rank hM hu hy,P.chartFlag_parameters hu hy,hF,hm,hj]
    with a hd hG hv hp hr hφ hF hm hj
  obtain ⟨hG,hdim,hR⟩ := hG
  obtain ⟨v,hi,hk⟩ := hv
  obtain ⟨hd',p,S,H,hp,hp₀,hS,hH,he,hU⟩ := hp
  have hv : LinearIndependent ℂ (fun i => fderiv ℂ p 0 (v i)) := by
    have hh : DifferentiableAt ℂ H (p 0) := by rw [hp₀]; exact hH.differentiableAt
    rw [he.fderiv_eq,fderiv_comp _ hh hp.differentiableAt,hp₀] at hi
    exact LinearIndependent.of_comp (fderiv ℂ H 0).toLinearMap hi
  have hZ : sdim (Z a) = k := congrArg (fun u : ℕ => (u : ℤ)) hd
  change V.data.a (P.B.Y a) - sdim (P.B.Y a) ≤ V.data.a (Z a) - sdim (Z a)
  by_cases h : V.data.a (Z a) < V.data.a (P.B.Y a)
  swap
  · have hk : k ≤ Locus.dimension P.B.N.s := by simpa using hv.fintype_card_le_finrank
    omega
  obtain ⟨h₀,T,hT,hstep⟩ := hm
  have hpol := (V.polarized D.i t ht).of_realIdentityGroup hT
  have hf := hF.self_of_nhds
  have hw := (weight_zero_iff_filtered hpol (F a).D.integral.real h₀ hstep).mpr hf.2.1
  have hA := rational_pointGroup V.weight V.label (B a) (hB a).basis
  obtain ⟨m,hm,hb⟩ := Jets.restricted_of_horizontal hG (F a).D hA hφ.1 hφ.2.1 hp hp₀ hS hU
    h₀ hpol.basis hstep hw hr.2.2 v hv hk (hF.mono fun _ h => h.2.1)
  have hk' : V.data.g (P.B.Y a) ≤ m := by
    rcases hj h with h | ⟨l,s,hs,h⟩
    · simp only [h,Nat.zero_le]
    by_contra! hn
    exact h.not_ge ((hm.weight_bound l s).trans (Nat.add_le_add_left (Nat.pow_le_pow_right hs hn) _))
  rw [hdim] at hb
  have hle : Filtered.rank (parabolicSpace V.label (P.chartFlag a 0)) (lieSpace hA) ≤ V.data.a (Z a) := hf.2.2
  omega

theorem HasDropJetTest.defect_le {D : V.ArithmeticPatch L} (hj : D.HasDropJetTest I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {k : ℕ} {Z : ℕ → Subvariety X} {W : ℕ → Matrix (Fin ν) (Fin k) ℂ} {s : Fin k → Fin n}
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k)
    (hW : Samples I u g (D.graph ∘ y) W)
    (hb : ∀ᶠ a in (I : Filter ℕ), ∃ B : M.ImmersedPlot (Z a) (y a) k,
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a) :
    ∃ z, ∃ P : D.Representative I u g y z, ∀ᶠ a in (I : Filter ℕ), V.data.e (P.B.Y a) ≤ V.data.e (Z a) := by
  have hm : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) := by
    filter_upwards [hb] with a h
    obtain ⟨B,_⟩ := h
    exact B.center ▸ B.lands.self_of_nhds
  exact (hj.rankTest hm).defect_le hs hM hu hy hd hW hb hh

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
