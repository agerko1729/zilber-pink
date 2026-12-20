import ZilberPink.PointSheetHeight
import ZilberPink.PointSheetDisplaced
import ZilberPink.PointSheetFlag
import ZilberPink.HorizontalJetComparison

/-!
# Interior comparison from arithmetic point witnesses

The sampling and order test use chart cost as the scale.
No arithmetic information about the displaced sample
itself is needed. It is approximated on the original
subvariety by a point of polynomial chart cost.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


variable {b : ℕ → X} {Z : ℕ → Subvariety X} {A : Set X} {c : ℕ}

theorem exclude_sheet_samples_rank (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hh : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hu : Tendsto u (I : Filter ℕ) atTop) (heq : u = M.chartCost ∘ Z)
    (hg : (c:ℝ) < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a^c) (b a))
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasRankJetTest I u g y Z) : False := by
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨(Nat.cast_nonneg _).trans hg.le,hu⟩
  have hdim : ∀ᶠ a in (I : Filter ℕ), ∃ k : Fin (n+1), (Order.height (Z a)).toNat = k.val :=
    .of_forall fun a => ⟨⟨_,Nat.lt_succ_of_le (ENat.toNat_le_of_le_coe (M.height_lt_ambient (Z a)).le)⟩,rfl⟩
  obtain ⟨k,hd⟩ := Ultrafilter.eventually_exists_iff.mp hdim
  have hxi : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have htest : ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (b a) := by
    filter_upwards [hb] with a h
    rw [← Nat.cast_pow]
    exact h.1
  have hbase := ProjectiveModel.baseSamples_of_separated hu htest
    (ht.eventually ((M.isOpen_points_chart L.j).mem_nhds hxi))
  obtain ⟨y,s,W,hy,hclose,hW,hb',hplot⟩ := ProjectiveModel.exists_samples_near hs
    ⟨Nat.cast_nonneg _,hu⟩ hg hc ht hxi D.germAnalytic_graph
    (M.near_of_forall x D.graph_projection) (hbase.mem.mono fun _ h => h.1) hd
  have ha : ∀ᶠ a in (I : Filter ℕ), y a ∈ A := hplot.mono fun a h => (hz a).1.1 h.1
  obtain ⟨w,N,hw,hw',hwZ⟩ := ProjectiveModel.exists_arithmetic_displacement hu hg.le hxi hb ht hy
    (hplot.mono fun _ h => h.1) hclose
  obtain ⟨Y,v,hv,hY,hh⟩ := hh.bounds hu hz (fun _ => by rw [heq]; rfl) (N := N)
    (hwZ.mono fun _ h => ⟨h.1,h.2.2⟩)
  obtain ⟨z,P,he⟩ := (hj y hy (hplot.mono fun _ h => h.1)).defect_le_of_nearby_witness hs hM hu' hy hd hW
    (hplot.mono fun _ h => h.2.2) hw hw' hY hv hh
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
  obtain ⟨hsmall,hdef⟩ := P.B.small hP hu hM
  obtain ⟨C⟩ := (hb' hbase).exists_locus hu
  have hZ : Z =ᶠ[(I : Filter ℕ)] P.B.Y := by
    filter_upwards [C.eq_of_residue P.B (hb' hbase) hP hu' hM hm hc,C.contains,
      P.B.inside_of_defined hP hu hA htA,hdef,he] with a hY hle ha hd he
    by_contra hn
    exact he.not_gt ((hz a).2 _ ⟨ha,hd⟩ (lt_of_le_of_ne (hY ▸ hle) hn))
  obtain ⟨a,hsmall,hZ,hbig⟩ := ((hsmall 2).and (hZ.and (hu.eventually (eventually_ge_atTop 2)))).exists
  have hcost : M.chartCost (P.B.Y a) = u a := by rw [← hZ,heq]; rfl
  change M.chartCost (P.B.Y a)^2 ≤ u a at hsmall
  rw [hcost] at hsmall
  nlinarith only [hsmall,hbig]

theorem exclude_sheet_samples_on (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hh : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hu : Tendsto u (I : Filter ℕ) atTop) (heq : u = M.chartCost ∘ Z)
    (hg : (c:ℝ) < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a^c) (b a))
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasDropJetTest I u g y) : False :=
  D.exclude_sheet_samples_rank hs hM hA hh hz hu heq hg hc ht hb (fun y hy hm => (hj y hy hm).rankTest hm)

theorem exclude_sheet_samples (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hh : V.HasPointHeightWitnesses A)
    (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hu : Tendsto u (I : Filter ℕ) atTop) (heq : u = M.chartCost ∘ Z)
    (hg : (c:ℝ) < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedSheet (Z a) (u a) (u a^c) (b a))
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ A) → D.HasDropJetTest I u g y) : False :=
  D.exclude_sheet_samples_on hs hM hA hh hz hu heq hg hc ht hb (fun y hy hm => hj y hy (hm.mono fun a h => (hz a).1.1 h))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
