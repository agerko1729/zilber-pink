import ZilberPink.DirichletIterationComparison
import ZilberPink.DirichletIterationLoad
import ZilberPink.DirichletIterationOps
import ZilberPink.DirichletIterationFour
import ZilberPink.DirichletIterationMean
import ZilberPink.DirichletIterationTranslation

/-!
# All derivatives of the mesh integrands on compact sheets
-/

/-!
## Shifts of the parameter along the edges of a mesh
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set
open scoped Topology ContDiff
noncomputable section

def advance (t d : ℂ) (v : Point) : Point := (t+v.1.re • d,v.2)

def travel (d : ℂ) : Point →L[ℝ] Point :=
  ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight d).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem advance_smooth (t d : ℂ) : ContDiff ℝ ∞ (advance t d) :=
  (contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_fst).smul contDiff_const)).prodMk contDiff_snd

theorem advance_add (t d : ℂ) (y p : Point) :
    advance t d (y+p) = travel d y + advance t d p := by
  apply Prod.ext
  · change t + (y.1+p.1).re • d = y.1.re • d + (t+p.1.re • d)
    rw [Complex.add_re,add_smul]
    abel
  rfl

def InBand (V : Set ℂ) (c t : ℂ) (s : ℝ) : Prop :=
  |s| < 1 ∧ Small c s ∧ t ∈ V ∧ ∀ i, t+s • direction i ∈ V

theorem inBand_near {U : Set ℂ} (ho : IsOpen U) {c t : ℂ} {s : ℝ} (h : InBand U c t s) :
    ∀ᶠ x in 𝓝 s, InBand U c t x := by
  have he : ∀ i, ∀ᶠ x in 𝓝 s, t+x • direction i ∈ U := by
    intro i
    exact (show Continuous (fun x : ℝ => t+x • direction i) by fun_prop).continuousAt.tendsto.eventually
      (ho.eventually_mem (h.2.2.2 i))
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h.1),
    ((continuous_id.mul_const c.re).abs.continuousAt).eventually (gt_mem_nhds h.2.1.1),
    ((continuous_id.mul_const c.im).abs.continuousAt).eventually (gt_mem_nhds h.2.1.2),
    eventually_all.mpr he] with y hy h₁ h₂ h₃
  exact ⟨hy,⟨h₁,h₂⟩,h.2.2.1,h₃⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : Type} {A : α → Point → F} {t : α → ℂ} {v : α → Point}

theorem BoundedJets.advanced {d : ℂ}
    (h : BoundedJets (fun i p => A i (p + advance (t i) d (v i))) 0) :
    BoundedJets (fun i p => A i (advance (t i) d (p+v i))) 0 :=
  (h.linear (travel d) (map_zero _)).congr fun i => .of_forall fun y => congrArg (A i) (advance_add _ _ y _)

theorem BoundedJets.lengths (hv : ∀ i, |(v i).1.re| < 1) :
    BoundedJets (fun i y => (y+v i).1.re) 0 := by
  let f : ℝ → ℝ := id
  have hh := BoundedJets.compact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (f := f) (fun _ _ => .of_forall fun _ => contDiffAt_id)
  let j := fun i => (⟨(v i).1.re,abs_le.mp (hv i).le⟩ : Icc (-1:ℝ) 1)
  exact (hh.select j).linear (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (map_zero _)

end
end ZilberPink.Energy.Dirichlet.Weighted

/-!
## Local and intrinsic integrands of the mesh comparison
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Function Matrix Filter Set MeasureTheory Hermitian Cut
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U : Set ℂ}
    (P : Packet X ρ K) (B : Deformation U) (c t : ℂ)

def kernel (p : Point) : ℝ := by
  classical
  let s := p.1.re
  exact step c (fun y => B.load (P.metric y) y p.2) (s,t) -
    if h : Small c s then B.load ((P.next h).metric t) t p.2 else 0

def moving (S : Sheet X) (j : Fin 4) := P.field S ∘ advance t (direction j)

def mixedField (S : Sheet X) (p : Point) := mean c p.1.re (fun j => P.moving t S j p)

def localKernel (S : Sheet X) (p : Point) :=
  (∑ j, mass c p.1.re j * (Dirichlet.density (P.moving t S j) (B.ratio ∘ advance t (direction j)) Z p).re) -
    (Dirichlet.density (P.mixedField c t S) (B.ratio ∘ advance t 0) Z p).re

theorem kernel_eq (ho : IsOpen U) {S : Sheet X} {u z : ℂ} (hb : InBand U c t u.re)
    (hz : z ∈ K) (hS : z ∈ S.region) :
    P.kernel B c t =ᶠ[𝓝 (u,z)] P.localKernel B c t S := by
  have hm (j : Fin 4) : MetricGerm (P.moving t S j) (u,z) :=
    (show MetricGerm (P.field S) (advance t (direction j) (u,z)) from
      P.smooth _ S z hz hS).reparam (advance_smooth _ _)
  have hs : Smooth (fun y : Point => y.1.re) (u,z) :=
    .of_forall fun _ => (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  have hA : MetricGerm (P.mixedField c t S) (u,z) := metric_mean hs hm hb.2.1
  filter_upwards [eventually_all.mpr (fun j => (hm j).near),hA.near,
    hs.at.continuousAt.tendsto.eventually (inBand_near ho hb),
    (continuous_snd.tendsto (u,z)).eventually (S.open_region.eventually_mem hS)] with p hm' hA' hb' hz'
  have h (j : Fin 4) := B.load_field (P.metric (t+p.1.re • direction j)) _ (hb'.2.2.2 j) hz'
    (hm' j) (fun _ => rfl) (μ := B.ratio ∘ advance t (direction j)) rfl
  have ha := B.load_field ((P.next hb'.2.1).metric t) t hb'.2.2.1 hz' hA' (fun _ => rfl)
    (μ := B.ratio ∘ advance t 0) (by simp [advance])
  simp only [kernel,localKernel,step_sum,dif_pos hb'.2.1,h,ha]

theorem integrable_load [Nonempty Ω] (hc : IsCompact K) (hk : K ⊆ X.base) :
    IntegrableOn (B.load (P.metric t) t) K := by
  have h : IntegrableOn (B.reference (P.metric t) t).baseDensity (B.domains K t) :=
    ContinuousOn.integrableOn_compact (hc.image (B.e t).continuous)
      ((B.reference (P.metric t) t).continuousOn_density.mono (image_mono hk))
  exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hc.isClosed.measurableSet
    (fun z _ => ((B.smooth t).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (B.e t).injective.injOn _).mp h

theorem margin_total [Nonempty Ω] (hc : IsCompact K) (hk : K ⊆ X.base) {s : ℝ} (hs : Small c s) :
    P.margin B c t s = total K (P.kernel B c t) s := by
  have hi (j : Fin 4) := (P.integrable_load B (t+s • direction j) hc hk).const_mul (mass c s j)
  dsimp only [total,kernel,Complex.ofReal_re]
  simp only [margin,nextPrice,dif_pos hs,step_sum,price,B.total_load _ _ hc.isClosed.measurableSet]
  rw [integral_sub (integrable_finsetSum _ (fun j _ => hi j)) ((P.next hs).integrable_load B t hc hk),
    integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul]

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet

/-!
## Variable weights in the last matrix average
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Matrix Hermitian
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type} {x : E} {r : ℕ} {c : ℂ} {b : ℝ}

theorem Sector.combine {A B : Mat r} (ha : Sector b A) (hc : Sector b B) (hb : 0 ≤ b)
    {t : ℝ} (ht : |t| < 1) : Sector b (Weighted.combine t A B) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  exact ha.convex hc hb (by linarith : 0 ≤ (1+t)/2) (by linarith : 0 ≤ (1-t)/2) (by ring)

theorem Sector.four {H : Fin 4 → Mat r} {s : ℝ} (h : Small c s) (hb : 0 ≤ b)
    (hp : ∀ i, Sector b (H i)) : Sector b (Weighted.four c s H) :=
  ((hp 0).combine (hp 1) hb h.1).combine
    ((hp 2).combine (hp 3) hb (by simpa only [neg_mul,abs_neg] using h.2)) hb (by simp)

theorem Sector.mean {H : Fin 4 → Mat r} {s : ℝ} (h : Small c s) (hb : 0 < b)
    (hp : ∀ i, Sector b (H i)) : Sector b (Weighted.mean c s H) :=
  (Sector.four h hb.le hp).combine ((Sector.four h hb.le (fun i => (hp i).inverse hb)).inverse hb) hb.le (by simp)

namespace BoundedJets

variable {s : α → E → ℝ} {H : Fin 4 → α → E → Mat r} {A B : α → E → Mat r}

theorem combine (hs : BoundedJets s x) (ha : BoundedJets A x) (hb : BoundedJets B x) :
    BoundedJets (fun i y => Weighted.combine (s i y) (A i y) (B i y)) x :=
  ((hs.map ((contDiff_const.add contDiff_id).div_const 2)).smul ha).add
    ((hs.map ((contDiff_const.sub contDiff_id).div_const 2)).smul hb)

theorem four (hs : BoundedJets s x) (ha : ∀ j, BoundedJets (H j) x) :
    BoundedJets (fun i y => Weighted.four c (s i y) (fun j => H j i y)) x :=
  (const 0).combine ((hs.map (contDiff_id.mul contDiff_const)).combine (ha 0) (ha 1))
    ((hs.map (contDiff_id.neg.mul contDiff_const)).combine (ha 2) (ha 3))

theorem mean (hs : BoundedJets s x) (ha : ∀ j, BoundedJets (H j) x) (hb : 0 < b)
    (h : ∀ i, Small c (s i x)) (hp : ∀ i j, Sector b (H j i x)) :
    BoundedJets (fun i y => Weighted.mean c (s i y) (fun j => H j i y)) x :=
  (const 0).combine (hs.four ha)
    ((hs.four (fun j => (ha j).inverse hb (fun i => hp i j))).inverse hb
      (fun i => Sector.four (h i) hb.le (fun j => (hp i j).inverse hb)))

theorem sum {β : Type} (J : Finset β) {f : β → α → E → ℝ} (hf : ∀ j, BoundedJets (f j) x) :
    BoundedJets (fun i y => ∑ j ∈ J, f j i y) x := by
  classical
  induction J using Finset.induction with
  | empty => simpa using const (α := α) (x := x) (0:ℝ)
  | @insert j K hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j).add ih

theorem mass (hs : BoundedJets s x) (j : Fin 4) (c : ℂ) :
    BoundedJets (fun i y => Weighted.mass c (s i y) j) x :=
  hs.map (((contDiff_const.add (contDiff_id.mul contDiff_const)).pow 2).div_const 4)

end BoundedJets

theorem density_translate (h : Point → Mat r) (μ : Point → ℂ) (v y : Point) :
    Dirichlet.density (fun w => h (w+v)) (fun w => μ (w+v)) Z y =
      Dirichlet.density h μ Z (y+v) := by
  have hs (u : Point × Point) : speed (fun w => h (w+v)) u y = speed h u (y+v) := by
    have he := fderiv_comp_add_right (𝕜 := ℝ) (f := h) (x := y) v
    exact congrArg (fun L : Point →L[ℝ] Mat r => (h (y+v))⁻¹ * (L u.1 + Complex.I • L u.2)) he
  simp only [Dirichlet.density,deformed,area,hopf,current,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.one_apply,Pi.inv_apply,Pi.star_apply,hs]

end
end ZilberPink.Energy.Dirichlet.Weighted

/-! ## Bounds on compact sheets -/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set MeasureTheory Hermitian Cut
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {α F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U V : Set ℂ} (B : Deformation U)

def Controlled (V : Set ℂ) : Prop := ∀ Y : Set ℂ, IsCompact Y →
    let f := fun i : ↥(V ×ˢ Y) => fun p => B.ratio (p+i.val)
    BoundedJets f 0 ∧ BoundedJets (fun i => (1-f i * star (f i))⁻¹) 0

theorem controlled_of_compact (hc : IsCompact V) (hV : V ⊆ U) : Controlled B V := by
  intro Y hY
  have h := fun (p : Point) (hp : p ∈ V ×ˢ Y) => (B.geometry (hV hp.1) p.2).2
  exact ⟨BoundedJets.compact (hc.prod hY) (fun p hp => (h p hp).1),
    BoundedJets.compact (hc.prod hY) (fun p hp => (h p hp).2)⟩

theorem controlled_zero (h : B.ratio = 0) : Controlled B univ := by
  intro Y _
  simp only [h,Pi.zero_apply]
  exact ⟨BoundedJets.const 0,BoundedJets.const ((1-0*star (0:ℂ))⁻¹)⟩

private theorem advance_bounded {v : α → Point} {t : α → ℂ} {Y : Set ℂ} {μ : Point → ℂ}
    (h : let f := fun i : ↥(V ×ˢ Y) => fun p => μ (p+i.val)
      BoundedJets f 0 ∧ BoundedJets (fun i => (1-f i * star (f i))⁻¹) 0)
    (hv : ∀ i, (v i).2 ∈ Y) (d : ℂ) (hd : ∀ i, t i+(v i).1.re • d ∈ V) :
    let g := fun i y => μ (advance (t i) d (y+v i))
    BoundedJets g 0 ∧ BoundedJets (fun i => (1-g i * star (g i))⁻¹) 0 := by
  let iy := fun i => (⟨advance (t i) d (v i),hd i,hv i⟩ : ↥(V ×ˢ Y))
  exact ⟨BoundedJets.advanced (A := fun _ => μ) (d := d) (t := t) (v := v) (h.1.select iy),
    BoundedJets.advanced (A := fun _ => (1-μ * star μ)⁻¹) (d := d) (t := t) (v := v) (h.2.select iy)⟩

namespace Packet

variable (P : Packet X ρ K) (S : Sheet X) {Y : Set ℂ} {c : ℂ}

theorem local_bounds (hp : P.Repeats) (hB : Controlled B V) (hY : IsCompact Y)
    (hK : Y ⊆ K) (hS : Y ⊆ S.region) (δ : α → {s // Small c s}) (n : α → ℕ)
    (t : α → ℂ) (v : α → Point) (hb : ∀ i, InBand V c (t i) (v i).1.re) (hv : ∀ i, (v i).2 ∈ Y) :
    BoundedJets (fun i y => (P.iterate (δ i).property (n i)).localKernel B c (t i) S (y+v i)) 0 := by
  let Q := fun i => P.iterate (δ i).property (n i)
  let H := fun j i y => (Q i).moving (t i) S j (y+v i)
  let M := fun i y => (Q i).mixedField c (t i) S (y+v i)
  let μ := fun d i y => B.ratio (advance (t i) d (y+v i))
  let s := fun i y => (y+v i).1.re
  have hs : BoundedJets s 0 := BoundedJets.lengths fun i => (hb i).1
  have hsmall (i : α) : Small c (s i 0) := by simpa only [s,zero_add] using (hb i).2.1
  obtain ⟨hA,b,hpos,hsec⟩ := P.uniform_centers S hp hY hK hS c
  let ix (j : Fin 4) (i : α) : {s // Small c s} × ℕ × ℂ × Y :=
    (δ i,n i,(advance (t i) (direction j) (v i)).1,⟨(v i).2,hv i⟩)
  have hH (j : Fin 4) : BoundedJets (H j) 0 :=
    BoundedJets.advanced (A := fun i => (Q i).field S) (d := direction j) (t := t) (v := v) (hA.select (ix j))
  have he (i : α) (j : Fin 4) : Sector b (H j i 0) := by
    have ha : Sector b ((Q i).field S (0+advance (t i) (direction j) (v i))) := hsec (ix j i)
    simpa only [H,moving,Function.comp_apply,zero_add] using ha
  have hM : BoundedJets M 0 := hs.mean hH hpos hsmall he
  have hms (i : α) : Sector b (M i 0) := Sector.mean (hsmall i) hpos (he i)
  have hl (d : ℂ) (hd : ∀ i, t i+(v i).1.re • d ∈ V) :
      BoundedJets (μ d) 0 ∧ BoundedJets (fun i => (1-μ d i * star (μ d i))⁻¹) 0 :=
    advance_bounded (hB Y hY) hv d hd
  have hu (j : Fin 4) : BoundedJets
      (fun i y => mass c (s i y) j * (Dirichlet.density (H j i) (μ (direction j) i) Z y).re) 0 := by
    obtain ⟨h₁,h₂⟩ := hl (direction j) fun i => (hb i).2.2.2 j
    exact (hs.mass j c).mul (((hH j).density ((hH j).inverse hpos (fun i => he i j)) h₁ h₂ Z).map Complex.reCLM.contDiff)
  obtain ⟨h₁,h₂⟩ := hl 0 (fun i => by simpa only [smul_zero,add_zero] using (hb i).2.2.1)
  have hJ := (BoundedJets.sum Finset.univ hu).sub
    ((hM.density (hM.inverse hpos hms) h₁ h₂ Z).map Complex.reCLM.contDiff)
  refine hJ.congr fun i => .of_forall fun y => ?_
  have hd (d : ℂ) (A : Point → Mat r) :
      Dirichlet.density (fun p => A (p+v i)) (μ d i) Z y =
        Dirichlet.density A (B.ratio ∘ advance (t i) d) Z (y+v i) :=
    density_translate A (B.ratio ∘ advance (t i) d) (v i) y
  simp only [Pi.sub_apply,Function.comp_apply,H,M,hd]
  rfl

end Packet
end
end ZilberPink.Energy.Dirichlet.Weighted
