import ZilberPink.DirichletWeightedSector
import ZilberPink.DirichletWeightedMesh

/-!
# Finite mixtures of matrix fields and their inverses
-/

/-!
## Accretive block matrices encoding one derivative
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Metric
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

abbrev Square (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def triangle (A B : Square ι) : Square (ι ⊕ ι) := fromBlocks A B 0 A

def triangular (ι : Type) [Fintype ι] : Square ι × Square ι →L[ℝ] Square (ι ⊕ ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => triangle p.1 p.2
    map_add' := by intros; simp only [triangle,Prod.fst_add,Prod.snd_add,fromBlocks_add,zero_add]
    map_smul' := by intros; simp [triangle,fromBlocks_smul] }

def upper (ι : Type) [Fintype ι] : Square (ι ⊕ ι) →L[ℝ] Square ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.toBlocks₁₂
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

omit [DecidableEq ι] in
theorem upper_triangle (A B : Square ι) : upper ι (triangle A B) = B := rfl

theorem triangle_inv {A B : Square ι} (h : IsUnit A.det) :
    (triangle A B)⁻¹ = triangle A⁻¹ (-(A⁻¹ * B * A⁻¹)) := by
  refine Matrix.inv_eq_left_inv ?_
  simp only [triangle,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_assoc,nonsing_inv_mul _ h,
    mul_one,add_neg_cancel,fromBlocks_one]

omit [DecidableEq ι] in
theorem Accretive.triangle {A : Square ι} (h : Accretive A) : Accretive (triangle A 0) := by
  intro x hx
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have hp : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! he
    apply hx
    funext j
    rcases j with i|i
    · exact congrFun he.1 i
    exact congrFun he.2 i
  have hh (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ A.mulVec w).re := by
    by_cases he : w = 0
    · simp [he]
    exact (h w he).le
  have he : star x ⬝ᵥ (Weighted.triangle A 0).mulVec x =
      star u ⬝ᵥ A.mulVec u + star v ⬝ᵥ A.mulVec v := by
    rw [Weighted.triangle,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,dotProduct,Fintype.sum_sum_type]
    rfl
  rw [he,Complex.add_re]
  rcases hp with ha|hb
  · exact add_pos_of_pos_of_nonneg (h u ha) (hh v)
  exact add_pos_of_nonneg_of_pos (hh u) (h v hb)

omit [DecidableEq ι] in
theorem exists_block_sector {K S : Set (Square ι)} (hk : IsCompact K) (hp : ∀ A ∈ K, Accretive A)
    (hs : IsCompact S) : ∃ b : ℝ, 0 < b ∧ ∀ A ∈ K, ∀ B ∈ S, Sector b (triangle A (b • B)) := by
  let F := fun p : ℝ × Square ι × Square ι => triangle p.2.1 (p.1 • p.2.2)
  have hf : Continuous F := (triangular ι).continuous.comp
    (continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd))
  obtain ⟨b,hb,he⟩ := exists_uniform_sector (hk.prod hs) hf (fun p h => by
    simpa only [F,zero_smul] using (hp p.1 h.1).triangle)
  exact ⟨b,hb,fun A ha B hB => he (A,B) ⟨ha,hB⟩⟩

end
end ZilberPink.Energy.Dirichlet.Weighted

/-! ## Lifting mixtures and inverses -/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set
open scoped Topology ComplexOrder Matrix.Norms.Frobenius ContDiff
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {F G : E → Square ι}

theorem smooth_inverse (hf : Smooth F x) (ha : IsUnit (F x).det) : Smooth F⁻¹ x := by
  have hh : ∀ᶠ y in 𝓝 x, IsUnit (F y) :=
    hf.at.continuousAt (Units.isOpen.mem_nhds ((isUnit_iff_isUnit_det _).mpr ha))
  filter_upwards [hf,hh] with y hy hu
  have he : F⁻¹ = Ring.inverse ∘ F := funext fun z => nonsing_inv_eq_ringInverse (F z)
  rw [he]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp y hy

inductive Mixture (S : Set (E → Square ι)) (x : E) : (E → Square ι) → Prop
  | seed (F : E → Square ι) (h : F ∈ S) : Mixture S x F
  | inv {F : E → Square ι} (h : Mixture S x F) : Mixture S x F⁻¹
  | blend {F G : E → Square ι} (h : Mixture S x F) (k : Mixture S x G)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) : Mixture S x (a • F + b • G)
  | congr {F G : E → Square ι} (h : Mixture S x F) (he : G =ᶠ[𝓝 x] F) : Mixture S x G

variable {S : Set (E → Square ι)} {b : ℝ}

theorem Mixture.bounds (h : Mixture S x F) (hb : 0 < b) (hf : ∀ G ∈ S, Smooth G x ∧ Sector b (G x)) :
    Smooth F x ∧ Sector b (F x) := by
  induction h with
  | seed G hG => exact hf G hG
  | inv _ ih => exact ⟨smooth_inverse ih.1 (ih.2.accretive hb).unit,ih.2.inverse hb⟩
  | @blend _ _ _ _ a c ha hc hs ih ik =>
    exact ⟨(ih.1.and ik.1).mono (fun _ hy => (hy.1.const_smul a).add (hy.2.const_smul c)),
      ih.2.convex ik.2 hb.le ha hc hs⟩
  | congr _ he ih =>
    exact ⟨((eventually_eventually_nhds.mpr he).and ih.1).mono (fun _ hy => hy.2.congr_of_eventuallyEq hy.1),
      he.eq_of_nhds.symm ▸ ih.2⟩

def liftJet (b : ℝ) (v : E) (F : E → Square ι) (x : E) : Square (ι ⊕ ι) :=
  triangle (F x) (b • D v F x)

omit [DecidableEq ι] in
theorem liftJet_smooth (h : Smooth F x) (b : ℝ) (v : E) : Smooth (liftJet b v F) x := by
  filter_upwards [h,h.D v] with y hy hd
  exact (triangular ι).contDiff.contDiffAt.comp y (hy.prodMk (hd.const_smul b))

omit [DecidableEq ι] in
theorem liftJet_congr (h : F =ᶠ[𝓝 x] G) (b : ℝ) (v : E) :
    liftJet b v F =ᶠ[𝓝 x] liftJet b v G := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have he : F =ᶠ[𝓝 y] G := hy
  have hd : D v F y = D v G y := DFunLike.congr_fun he.fderiv_eq v
  rw [liftJet,liftJet,he.eq_of_nhds,hd]

omit [DecidableEq ι] in
theorem liftJet_blend (hf : Smooth F x) (hg : Smooth G x) (a b c : ℝ) (v : E) :
    liftJet c v (a • F + b • G) =ᶠ[𝓝 x] a • liftJet c v F + b • liftJet c v G := by
  filter_upwards [hf.near,hg.near] with y hy hz
  have ha : Smooth (a • F) y := hy.mono fun _ hu => hu.const_smul a
  have hb : Smooth (b • G) y := hz.mono fun _ hu => hu.const_smul b
  simp only [liftJet,Pi.smul_apply,Pi.add_apply,D_add_smooth ha hb,D_smul_real hy,D_smul_real hz,
    triangle,fromBlocks_smul,fromBlocks_add,smul_zero,zero_add,smul_add,smul_comm c a,smul_comm c b]

theorem liftJet_inverse (hf : Smooth F x) (ha : IsUnit (F x).det) (b : ℝ) (v : E) :
    liftJet b v F⁻¹ =ᶠ[𝓝 x] (liftJet b v F)⁻¹ := by
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (F y).det :=
    (hf.at.continuousAt.tendsto.eventually (Units.isOpen.eventually_mem ((isUnit_iff_isUnit_det _).mpr ha))).mono
      fun _ h => (isUnit_iff_isUnit_det _).mp h
  filter_upwards [hf.near,(smooth_inverse hf ha).near,eventually_eventually_nhds.mpr hu] with y hy hv hh
  have he : F⁻¹ * F =ᶠ[𝓝 y] fun _ => 1 := hh.mono fun _ h => nonsing_inv_mul _ h
  have hd := ((hv.diff.hasFDerivAt.mul' hy.diff.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_const (1 : Square ι) y)
  have hz : (F y)⁻¹ * D v F y + D v F⁻¹ y * F y = 0 := DFunLike.congr_fun hd v
  symm
  refine Matrix.inv_eq_left_inv ?_
  simp only [liftJet,triangle,Pi.inv_apply,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,
    nonsing_inv_mul _ hh.self_of_nhds,mul_smul_comm,smul_mul_assoc,← smul_add,hz,smul_zero,fromBlocks_one]

theorem Mixture.lift (h : Mixture S x F) (hb : 0 < b) (hf : ∀ G ∈ S, Smooth G x ∧ Sector b (G x))
    (a : ℝ) (v : E) : Mixture (liftJet a v '' S) x (liftJet a v F) := by
  induction h with
  | seed G hG => exact .seed _ ⟨G,hG,rfl⟩
  | inv h ih =>
    obtain ⟨hs,hb'⟩ := h.bounds hb hf
    exact ih.inv.congr (liftJet_inverse hs (hb'.accretive hb).unit a v)
  | blend h k hu hv he ih ik =>
    exact (ih.blend ik hu hv he).congr (liftJet_blend (h.bounds hb hf).1 (k.bounds hb hf).1 _ _ a v)
  | congr _ he ih => exact ih.congr (liftJet_congr he a v)

end
end ZilberPink.Energy.Dirichlet.Weighted
