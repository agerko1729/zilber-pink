import ZilberPink.HorizontalJetEstimate
import ZilberPink.ABHDisplace
import ZilberPink.ABHClosed

/-!
# Arithmetic comparison using horizontal jet orders

For separated samples the component contains the sampled
subvariety. Without separation we retain the limiting
point and the defect inequality for use in descent.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


variable {τ : ℝ} {b : ℕ → X} {Z : ℕ → Subvariety X} {A : Set X}

theorem exists_jet_comparison_rank (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hu : 0 ≤ τ ∧ Tendsto u (I : Filter ℕ) atTop) (hg : τ < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), b a ∈ (Z a : Set X) ∧ (Z a : Set X) ⊆ A)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a)
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasRankJetTest I u g y Z) :
    ∃ (t : ℕ → X) (Y : ℕ → Subvariety X), Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      Subpower I (M.chartCost ∘ Y) u ∧
      (∀ᶠ a in (I : Filter ℕ), t a ∈ (Y a : Set X) ∧ Y a ∈ M.arithmeticInside A ∧ V.data.e (Y a) ≤ V.data.e (Z a)) ∧
      (M.BaseSamples I u τ L.j Z b → ∀ᶠ a in (I : Filter ℕ), Z a ≤ Y a) := by
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨hu.1.trans hg.le,hu.2⟩
  have hdim : ∀ᶠ a in (I : Filter ℕ), ∃ k : Fin (n+1), (Order.height (Z a)).toNat = k.val :=
    .of_forall fun a => ⟨⟨_,Nat.lt_succ_of_le (ENat.toNat_le_of_le_coe (M.height_lt_ambient (Z a)).le)⟩,rfl⟩
  obtain ⟨k,hd⟩ := Ultrafilter.eventually_exists_iff.mp hdim
  have hxi : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨y,s,W,hy,_,hW,hb',hplot⟩ := ProjectiveModel.exists_samples_near hs hu hg hc ht hxi D.germAnalytic_graph
    (M.near_of_forall x D.graph_projection) (hb.mono fun _ h => h.1) hd
  have ha : ∀ᶠ a in (I : Filter ℕ), y a ∈ A := (hb.and hplot).mono fun _ h => h.1.2 h.2.1
  obtain ⟨z,P,he⟩ := (hj y hy (hplot.mono fun _ h => h.1)).defect_le hs hM hu' hy hd hW (hplot.mono fun _ h => h.2.2) hh
  let t := (L.g ∘ L.q ∘ FrameTuple.base n r) ∘ z
  have hP := D.residue_baseSamples hM hu' hy P.close P.gap P.N
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - M.chart L.j (t a) i) := by
    apply (P.close (Fin.castAdd (r*r) i)).congr
    filter_upwards [P.chart hM hu' hy] with a h
    have he : FrameTuple.base n r (D.graph (y a)) = M.chart L.j (y a) := FrameTuple.base_pack _ _
    exact congrArg₂ (· - ·) (congrFun he i) (congrFun h.symm i)
  have hm (i) : Moderate I u g (fun a => M.chart L.j (y a) i) :=
    Sampling.moderate_of_limit hu' (tendsto_pi_nhds.mp ((M.continuousAt_chart hxi).tendsto.comp hy) i)
  have htA := hP.mem_of_negligible hu' hm hc hA (ha.and (hplot.mono fun _ h => h.2.1))
  obtain ⟨hsmall,hdef⟩ := P.B.small hP hu.2 hM
  refine ⟨t,P.B.Y,P.basePoint_limit hu' hy,hsmall,?_,?_⟩
  · filter_upwards [P.B.contains,hP.mem,P.B.inside_of_defined hP hu.2 hA htA,hdef,he] with a hle hm ha hd he
    exact ⟨hle hm.1,⟨ha,hd⟩,he⟩
  intro hb
  obtain ⟨C⟩ := (hb' hb).exists_locus hu.2
  filter_upwards [C.eq_of_residue P.B (hb' hb) hP hu' hM hm hc,C.contains] with a he h
  exact he ▸ h

theorem exists_jet_comparison_on (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hu : 0 ≤ τ ∧ Tendsto u (I : Filter ℕ) atTop) (hg : τ < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), b a ∈ (Z a : Set X) ∧ (Z a : Set X) ⊆ A)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a)
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasDropJetTest I u g y) :
    ∃ (t : ℕ → X) (Y : ℕ → Subvariety X), Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      Subpower I (M.chartCost ∘ Y) u ∧
      (∀ᶠ a in (I : Filter ℕ), t a ∈ (Y a : Set X) ∧ Y a ∈ M.arithmeticInside A ∧ V.data.e (Y a) ≤ V.data.e (Z a)) ∧
      (M.BaseSamples I u τ L.j Z b → ∀ᶠ a in (I : Filter ℕ), Z a ≤ Y a) :=
  D.exists_jet_comparison_rank hs hM hA hu hg hc ht hb hh (fun y hy hm => (hj y hy hm).rankTest hm)

theorem exists_jet_comparison (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hu : 0 ≤ τ ∧ Tendsto u (I : Filter ℕ) atTop) (hg : τ < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), b a ∈ (Z a : Set X) ∧ (Z a : Set X) ⊆ A)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a)
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ A) → D.HasDropJetTest I u g y) :
    ∃ (t : ℕ → X) (Y : ℕ → Subvariety X), Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      Subpower I (M.chartCost ∘ Y) u ∧
      (∀ᶠ a in (I : Filter ℕ), t a ∈ (Y a : Set X) ∧ Y a ∈ M.arithmeticInside A ∧ V.data.e (Y a) ≤ V.data.e (Z a)) ∧
      (M.BaseSamples I u τ L.j Z b → ∀ᶠ a in (I : Filter ℕ), Z a ≤ Y a) :=
  D.exists_jet_comparison_on hs hM hA hu hg hc ht hb hh (fun y hy hm => hj y hy ((hb.and hm).mono fun _ h => h.1.2 h.2))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
