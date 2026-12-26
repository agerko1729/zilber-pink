import ZilberPink.Spectrum.Square.Height
import ZilberPink.Spectrum.Square.Lower
import ZilberPink.Spectrum.Square.Upper

/-!
# Height exclusion in placement-price units

The remainder clause in §A3 of OpenAI's *Adelic comparison for
tensors and Hodge filtrations* allows a zero tensor at any place.
A gap in placement prices becomes a logarithmic spectral gap at
positive width. At zero width only the zero remainder is possible,
so a nonzero entry of the full power gives the product-formula
obstruction directly.
-/

namespace ZilberPink.Spectrum.Square
open Tensor Filter NumberField
noncomputable section
variable {κ : Type} {K : Type*} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Field K] [NumberField K] [Scaling K]
  {W : Config ℂ → ℝ} (G : ModularFamily K W) (f : κ → ℂ)
  (X : Regular κ K) (s : Finset (Places K))

/-- For any fixed positive price gap and negative weighted sum
of error rates, all sufficiently high powers exclude simultaneous
local decompositions. Zero remainders are exempt from the gap. -/
def PriceExclusion : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ a : Places K → ℝ, (∑ v ∈ s, Scaled.weight v * a v) < 0 →
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v ∈ s, ∃ E Z : (X.val.power n).Index → K,
      (X.val.power n).val = E + Z ∧
      (ofRaw {X.val.power n with val := Z} ≠ 0 →
        G.prices (Config.of f) (ofRaw {X.val.power n with val := Z}) ≤
          n * (G.prices (Config.of f) (ofRaw X.val) - δ)) ∧
      (Scaled.placesNorm v).norm {X.val.power n with val := E} ≤ Real.exp (a v)^n

omit [Nontrivial κ] in
/-- A full nonzero power cannot have local error rates with a
negative weighted sum when all omitted norms are at most one. -/
private theorem full_power (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1)
    {n : ℕ} (hn : 0 < n) (a : Places K → ℝ)
    (h : ∀ v ∈ s, (Scaled.placesNorm v).norm (X.val.power n) ≤ Real.exp (a v)^n) :
    0 ≤ ∑ v ∈ s, Scaled.weight v * a v := by
  let A := X.val.power n
  obtain ⟨x,hx⟩ := (X.power n).property
  change A.val x ≠ 0 at hx
  have hb (v : Places K) : Scaled.placesAbs v (A.val x) ≤ (Scaled.placesNorm v).norm A := by
    simpa only [Scaled.placesNorm_a] using (Scaled.placesNorm v).entry_le A x
  have hi (v : Places K) (hv : v ∉ s) : Scaled.placesAbs v (A.val x) ≤ 1 := by
    refine (hb v).trans ?_
    rw [show A = X.val.power n from rfl, LocalNorm.power]
    exact pow_le_one₀ ((Scaled.placesNorm v).nonneg _) (hout v hv)
  have hm : 0 ≤ (n:ℝ) * ∑ v ∈ s, Scaled.weight v * a v := by
    rw [Finset.mul_sum]
    refine (Scaled.log_product_nonneg s hx hi).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [mul_left_comm (n:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Scaled.weight_pos v).le
    apply (Real.log_le_iff_le_exp ((Scaled.placesAbs v).pos hx)).mpr
    rw [Real.exp_nat_mul]
    exact (hb v).trans (h v hv)
  exact nonneg_of_mul_nonneg_right hm (Nat.cast_pos.mpr hn)

/-- Only a positive-width placement needs a normalized height
estimate. No such estimate is needed when the width vanishes. -/
theorem price_exclusion (hw : 0 ≤ W (Config.of f))
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1)
    (hh : 0 < W (Config.of f) →
      Local.HeightExclusion (G.eval (Config.of f)) Scaled.placesNorm Scaled.weight X s 0) :
    PriceExclusion G f X s := by
  intro δ hδ a ha
  rcases hw.eq_or_lt with hzero | hp
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro h
    apply ha.not_ge
    refine full_power X s hout hn a fun v hv => ?_
    obtain ⟨E,Z,hs,hZ,hE⟩ := h v hv
    have hz : Z = 0 := by
      funext x
      change Z x = 0
      by_contra hx
      have hbad := hZ ((nonzero_iff _).mpr ⟨x,hx⟩)
      simp only [SpectralFamily.prices, ← hzero, zero_mul, zero_sub] at hbad
      exact (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (neg_neg_of_pos hδ)).not_ge hbad
    rw [hz,add_zero] at hs
    rw [← hs] at hE
    exact hE
  filter_upwards [hh hp (δ / W (Config.of f)) (div_pos hδ hp) a ha] with n hn
  intro h
  apply hn
  intro v hv
  obtain ⟨E,Z,hs,hZ,hE⟩ := h v hv
  refine ⟨E,Z,hs,?_,hE⟩
  by_cases hz : ofRaw {X.val.power n with val := Z} = 0
  · rw [hz,map_zero]
    positivity
  rw [← Real.exp_nat_mul]
  apply Real.le_exp_of_log_le
  apply (mul_le_mul_iff_right₀ hp).mp
  have hgap := hZ hz
  unfold SpectralFamily.prices at hgap
  rw [mul_left_comm (W (Config.of f)), mul_sub, mul_div_cancel₀ _ hp.ne']
  exact hgap

variable [IsTotallyComplex K]

/-- Conditional on the lattice estimates, every complex placement
satisfies height exclusion in the original price units. -/
theorem plane_price_height (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)
    (o : κ) (hG : LatticeEstimates G o) (f : κ → ℂ) (X : Regular κ K) (s : Finset (Places K))
    (hs : Finset.univ.disjSum (above K Nat.prime_two) ⊆ s)
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) :
    PriceExclusion G f X s :=
  price_exclusion G f X s (hw _) hout (fun hp => plane_height G hw hd hdil o hG f hp X s hs hout)

end
end ZilberPink.Spectrum.Square

/-!
## Amplification of a tile on a square

This proves a discrete form of the estimates in §A4 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, sufficient
for height exclusion. The label cost is chosen first using the
lower estimate. It determines how fine the mesh must be for
the upper estimate. Both then use the same retained mesh.
-/

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Scaled Filter ModularFamily
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    {K : Type*} [Field K] [NumberField K] [Scaling K] {W : Config ℂ → ℝ} (G : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)
    (hm : G.IsMinimal)

include hw hd hdil hm

theorem amplifies (v : κ → Micro.Site) :
    let C := Config.of (Micro.point ∘ v)
    ∃ w : ℝ, 1 ≤ w ∧ ∀ (A : Finset (FinitePlace K)) (T : Raw κ K), ofRaw T ≠ 0 →
      ∀ e z, Amplifies (G.eval C) (W C) w A T e z := by
  classical
  let C := Config.of (Micro.point ∘ v)
  obtain ⟨a,ha⟩ := Finite.exists_le (fun i => ‖v i‖)
  obtain ⟨m,hma⟩ := exists_nat_gt a
  obtain ⟨w,hw',hupper⟩ := Scaffold.upper G hw hd hdil v m (fun i => (ha i).trans hma.le)
  refine ⟨w,hw',fun A T hT e z => ?_⟩
  let H := G.prices C (ofRaw T)
  obtain ⟨D,δ,hδ,hlow⟩ := Micro.lower_sum G hw hd hdil hm v m (ofRaw T) (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨B⟩ := budget H hδ
  obtain ⟨E,γ,hγ,hup⟩ := hupper T e z B.q B.label_pos
  let U := (D ∪ E).image asPlane
  obtain ⟨R⟩ := exists_mesh G hw hd U (lt_min B.pos hγ)
  have hD t (ht : t ∈ D) : asPlane t ∈ U :=
    Finset.mem_image_of_mem _ (Finset.mem_union_left _ ht)
  have hE t (ht : t ∈ E) : asPlane t ∈ U :=
    Finset.mem_image_of_mem _ (Finset.mem_union_right _ ht)
  have hH : 0 ≤ H := by
    have h : 1 ≤ G.eval C (ofRaw T) := by simpa using G.mono C _ _ (bounded_blocked.one hT)
    exact mul_nonneg (hw C) (Real.log_nonneg h)
  refine Scaffold.amplifies (Scaffold.anchors R.anchor) B.q m v T B.label_pos hT (G.eval C)
    (W C) w (W R.C) (Real.log B.q) hw' R.positive
    (show 2 < 2*Real.log B.q + H by linarith only [B.price_pos,hH])
    A e z (meshPoint G R.C) R.U (G.mono R.C) R.openU R.mem ?_ (hup R hE (min_le_right _ _))
  filter_upwards [hlow, Scaffold.piece_small (sq_pos_of_pos B.eta_pos)] with k hlo hk
  intro F hF p hp S b hb hagree
  exact lower R B m v T D hD (min_le_left _ _) hT hk hlo F hF p hp hb hagree

theorem lattice_estimates (o : κ) : LatticeEstimates G o := by
  intro g _ _ h _
  choose x y hx hy using h
  let v (i : κ) : Micro.Site := (x i,y i)
  have he : g = Micro.point ∘ v := funext fun i => Complex.ext (hx i) (hy i)
  rw [he]
  exact amplifies G hw hd hdil hm v

end
end ZilberPink.Spectrum.Square

/-!
## The height bound on a minimal modular plane

This is the height lemma of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*, §A3, for a totally complex
number field. The proof assumes a minimal modular family on
the Euclidean plane. Its existence is reduced below to a
single noncomparison of rational tensors. Its proof from OpenAI,
*Arithmetic tensor geometry*, is still missing in Lean.
-/

namespace ZilberPink.Spectrum.Local
open Tensor Filter
noncomputable section
variable {κ : Type} {K V : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Field K]
  {f : Tensor κ K →+* ℝ} {F : V → LocalNorm κ K} {w : V → ℝ}
  {X : Regular κ K} {s s' : Finset V} {b : ℝ}

/-- Shrink the set in a height exclusion by assigning rate zero
to the omitted places. Only the norms at the removed places matter. -/
theorem HeightExclusion.mono_places (h : HeightExclusion f F w X s' b)
    (hs : s ⊆ s') (hout : ∀ v ∈ s', v ∉ s → (F v).norm X.val ≤ 1) :
    HeightExclusion f F w X s b := by
  classical
  intro δ hδ a ha
  let a' (v : V) := if v ∈ s then a v else 0
  have he : ∑ v ∈ s', w v * a' v = ∑ v ∈ s, w v * a v := calc
    _ = ∑ v ∈ s, w v * a' v :=
      (Finset.sum_subset hs (fun v _ hv => by simp [a', hv])).symm
    _ = _ := Finset.sum_congr rfl fun v hv => by simp [a', hv]
  filter_upwards [h δ hδ a' (he.trans_lt ha)] with n hn
  intro hsplit
  apply hn
  intro v hv
  by_cases hvs : v ∈ s
  · simpa only [a', if_pos hvs] using hsplit v hvs
  refine ⟨(X.val.power n).val, 0, (add_zero _).symm, ?_, ?_⟩
  · have hz : ofRaw {X.val.power n with val := 0} = (0 : Tensor κ K) := by
      rw [← Tensor.zero, Tensor.eq_iff, Raw.zero_iff]
      intro x
      rfl
    rw [hz, map_zero]
    positivity
  change (F v).norm (X.val.power n) ≤ _
  rw [LocalNorm.power, show a' v = 0 from if_neg hvs, Real.exp_zero, one_pow]
  exact pow_le_one₀ ((F v).nonneg _) (hout v hv hvs)

end
end ZilberPink.Spectrum.Local

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Local MeasureTheory
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} (G : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  (hm : G.IsMinimal) (f : κ → ℂ)

include hw hd hm

/-- The normalized height estimate only requires that the local
norm at every omitted place be at most one. -/
theorem minimal_height (hp : 0 < W (Config.of f)) (X : Regular κ K) (s : Finset (Places K))
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) :
    HeightExclusion (G.eval (Config.of f)) Scaled.placesNorm Scaled.weight X s 0 := by
  classical
  let s' := s ∪ Finset.univ.disjSum (above K Nat.prime_two)
  have hs : s ⊆ s' := Finset.subset_union_left
  let o := Classical.arbitrary κ
  have hu := G.homogeneous_of_minimal hw hd hm
  have hh := plane_height G hw hd hu o (lattice_estimates G hw hd hu hm o) f hp X s' Finset.subset_union_right
    (fun v hv => hout v fun h => hv (hs h))
  exact hh.mono_places hs (fun v _ => hout v)

/-- The same omission criterion suffices in price units, even
for placements of width zero. -/
theorem minimal_price_height (X : Regular κ K) (s : Finset (Places K))
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) :
    PriceExclusion G f X s :=
  price_exclusion G f X s (hw _) hout (fun hp => minimal_height G hw hd hm f hp X s hout)

/-- For fixed positive-width positions and exponent, one
probability law works for every nonzero tensor and finite place set
satisfying the omission criterion. -/
theorem minimal_distribution (hp : 0 < W (Config.of f)) (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    let P := G.eval (Config.of f)
    let Ω := Samples (costsAt P Scaled.placesNorm q)
    letI := borel Ω
    ∃ μ : ProbabilityMeasure Ω, ∀ (X : Regular κ K) (s : Finset (Places K)),
      (∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) →
      0 ≤ ∫ ψ, ∑ v ∈ s, Scaled.weight v * (Real.log ((ψ v).value X) - geometric P q X)
        ∂(μ : Measure Ω) := by
  let P := G.eval (Config.of f)
  let Ω := Samples (costsAt P Scaled.placesNorm q)
  borelize Ω
  obtain ⟨μ,hμ⟩ := product_distribution P Scaled.placesNorm Scaled.weight
    (fun _ _ h => G.mono _ _ _ (blocked_of_le h)) hq hq' (fun v => (Scaled.weight_pos v).le)
    ∅ (fun _ => 0) (by simp) (fun X s _ => minimal_height G hw hd hm f hp X s)
  exact ⟨μ,fun X s hout => by simpa only [zero_mul] using hμ X s (Finset.empty_subset _) hout⟩

omit hw hd hm in
/-- A single failure of comparison over the rationals would provide
a plane with height exclusion for every tensor and placement. -/
theorem price_plane_iff (K : Type*) [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K] :
    (∃ (V : Config ℂ → ℝ) (F : ModularFamily K V),
      (∀ C, 0 ≤ V C) ∧ (∀ x y, V (Config.pair x y) = dist x y) ∧ F.IsMinimal ∧
      ∀ (C : Config ℂ) (X : Regular C.leg K) (s : Finset (Places K)),
        (∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) → PriceExclusion F C.point X s) ↔ ¬blocked (across ℚ) (around ℚ) := by
  rw [← plane_iff_rational_obstruction K]
  refine ⟨fun ⟨V,F,hV,hpair,_,_⟩ => ⟨V,F,hV,hpair⟩,fun h => ?_⟩
  obtain ⟨V,F,hV,hpair,hmin,_⟩ := minimal_plane_of_square K ((plane_iff_square K).mp h)
  exact ⟨V,F,hV,hpair,hmin,fun C => minimal_price_height F hV hpair hmin C.point⟩

end
end ZilberPink.Spectrum.Square
