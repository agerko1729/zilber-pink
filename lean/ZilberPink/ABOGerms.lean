import ZilberPink.ABOSamples
import ZilberPink.ABODisplacement
import ZilberPink.ABMMotion

/-!
# Moving samples in boundary strips

The germs, their frame agreement and the width of the
strip may depend on the enlarged scale. A finite choice
of lifted charts suffices. The depth exponent is uniform.
-/

/-!
## Fixed tests throughout a bounded strip

The choice of a logarithm may change the path marking.
The decay estimate works for every logarithm with bounded
real part, including choices on overlapping strips.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.BoundaryChart

open HalfplaneProduct
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (D : M.BoundaryChart) {x : X}

def IsLift (S : HolomorphicSector M x D.K D.k) : Prop :=
  ∀ (p : D.K) z, z ∈ upper D.k → (S.lift (p,z)).proj = M.point (D.base (p,z))

theorem strip_decay (hM : M.StableOverAlgebraics) {S : HolomorphicSector M x D.K D.k}
    (hS : D.IsLift S) (A : ℝ) :
    ∃ (R : ℝ) (b : ℕ), 0 ≤ R ∧ ∀ (p : D.K) (z : Vec D.k) (y : X),
      (S.lift (p,z)).proj = M.point y → (∀ i, 1 ≤ (z i).im) →
      (∀ i, |(z i).re| ≤ A) → M.SectorDecay b R 1 y z := by
  obtain ⟨R,b,hR,hb⟩ := D.sectorDecay hM
  refine ⟨max A R,b,hR.trans (le_max_right _ _),fun p z y hy hz ha => ?_⟩
  have hu : z ∈ upper D.k := fun i => zero_lt_one.trans_le (hz i)
  have he : D.base (p,z) = y := congrArg M.value ((hS p z hu).symm.trans hy)
  obtain ⟨hj,hf⟩ := D.base_spec (D.subset_U p.property) hu
  rw [he] at hj hf
  obtain ⟨w,hw,hw',hr⟩ := exists_logarithm (disk_small hz) (disk_ne z)
  have hd := hb b le_rfl p w y hw' hr hj (by rwa [hw])
  intro i
  have hi : ‖disk w i‖ = ‖disk z i‖ := congrArg (fun u : Vec D.k => ‖u i‖) hw
  rw [norm_disk,norm_disk] at hi
  have he' : (w i).im = (z i).im := neg_inj.mp (Real.exp_injective hi)
  obtain ⟨_,j,hj,q,hq,hn,hle⟩ := hd i
  rw [he'] at hle
  exact ⟨(ha i).trans (le_max_left _ _),j,hj,q,hq,hn,
    hle.trans (Real.exp_le_exp.mpr (sub_le_sub_right (le_max_right _ _) _))⟩

end
end ZilberPink.Coordinates.ProjectiveModel.BoundaryChart

/-! ## From strips to sector germs -/

namespace ZilberPink.Coordinates.Variation

open Set Filter Precision Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X} {u : ℕ → ℕ} {g : ℝ}
    {T : M.BoundaryChart}

/-- Agreement with a sector marking for some logarithms in a bounded strip. -/
def AffineGerms.InStrip (D : V.AffineGerms I u g Z)
    (S : HolomorphicSector M x T.K T.k) (b : ℕ → X) (c : ℕ) (A : ℝ) : Prop :=
  (∀ i, Negligible I (V.intrinsicScale ∘ Z) c (fun a => M.chart D.j (b a) i - M.chart D.j (D.y a) i)) ∧
  ∀ᶠ a in (I : Filter ℕ), M.rep (b a) D.j ≠ 0 ∧ D.y a ∈ (Z a : Set X) ∧ M.rep (D.y a) D.j ≠ 0 ∧
    ∃ (p : T.K) (z : Vec T.k) (γ : Path (M.point (D.y a)) (M.point x)),
      S.lift (p,z) = ⟨M.point (D.y a),.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
      (∀ i, |(z i).re| ≤ A) ∧ (frameValue D.S (D.x a)).det ≠ 0 ∧
      ∀ i, step V.label (frameValue D.S (D.x a)) i = step V.label (V.transportedFrame γ).val i

variable {b : ℕ → X} {c : ℕ} (hM : M.StableOverAlgebraics)
    (hu : Tendsto (V.intrinsicScale ∘ Z) (I : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ),
      M.SeparatedTests (Z a) (V.intrinsicScale (Z a)) ((V.intrinsicScale (Z a):ℝ)^c) (b a))

include hM hu hb in
theorem AffineGerms.InStrip.inSector {D : V.AffineGerms I u g Z}
    {S : HolomorphicSector M x T.K T.k} (hS : T.IsLift S) {A : ℝ} (h : D.InStrip S b c A) :
    D.InSector S b c (c+2) := by
  obtain ⟨R,k,hR,hT⟩ := T.strip_decay hM hS A
  obtain ⟨B,hB⟩ := exists_nat_ge (2+2*R)
  have ht := ProjectiveModel.separatedTests_move_fixed hu hb (h.2.mono fun _ ha => ha.1)
    (h.2.mono fun _ ha => ⟨ha.2.1,ha.2.2.1⟩) h.1 k
  refine ⟨h.1,?_⟩
  filter_upwards [h.2,ht,hu.eventually (eventually_ge_atTop B)] with a ha ht hu
  obtain ⟨hj,hy,hj',p,z,γ,he,hz,hr,hd,hf⟩ := ha
  refine ⟨hj,hy,hj',p,z,γ,he,hz,?_,hd,hf⟩
  have hh := hT p z (D.y a) (congrArg PathCover.Total.proj he) hz hr
  have hn := ht.sector_depth (by positivity) hR zero_lt_one (fun i => zero_le_one.trans (hz i)) hh
  let t : ℝ := V.intrinsicScale (Z a)
  have hbig : 2+2*R ≤ t := hB.trans (Nat.cast_le.mpr hu)
  have ht' : 1 ≤ t := by linarith only [hbig,hR]
  change ‖z‖ ≤ R + (t^(c+1)+R)/1 at hn
  change 1+‖z‖ ≤ t^(c+2)
  calc
    _ ≤ 1+2*R + t^(c+1) := by linarith only [hn]
    _ ≤ (1+2*R)*t^(c+1) + t^(c+1) := add_le_add_left
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')) _
    _ = t^(c+1)*(2+2*R) := by ring
    _ ≤ t^(c+1)*t := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = _ := (pow_succ t (c+1)).symm

include hM hu hb in
theorem hasSectorGerms_of_strips {ι : Type} [Finite ι] (T : ι → M.BoundaryChart)
    (S : ∀ i, HolomorphicSector M x (T i).K (T i).k) (hS : ∀ i, (T i).IsLift (S i))
    (h : ∀ d : ℕ, ∃ e : ℕ, d ≤ e ∧ ∃ (i : ι) (g : ℝ), (c:ℝ) ≤ g ∧
      ∃ (D : V.AffineGerms I (fun a => V.intrinsicScale (Z a)^e) g Z) (A : ℝ), D.InStrip (S i) b c A) :
    V.HasSectorGerms I Z b c := by
  obtain ⟨i,hi⟩ := frequently_exists.mp (frequently_atTop.mpr h)
  refine ⟨x,(T i).K,inferInstance,inferInstance,(T i).k,S i,c+2,fun d => ?_⟩
  obtain ⟨e,he,g,hg,D,A,hD⟩ := frequently_atTop.mp hi d
  exact ⟨e,he,g,hg,D,hD.inSector hM hu hb (hS i)⟩

end
end ZilberPink.Coordinates.Variation
