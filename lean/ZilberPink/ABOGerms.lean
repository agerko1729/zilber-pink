import ZilberPink.ABOStrip
import ZilberPink.ABODisplacement
import ZilberPink.ABMMotion

/-!
# Moving samples in boundary strips

The germs, their frame agreement and the width of the
strip may depend on the enlarged scale. A finite choice
of lifted charts suffices. The depth exponent is uniform.
-/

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
