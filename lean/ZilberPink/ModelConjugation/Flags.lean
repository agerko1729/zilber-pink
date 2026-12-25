import ZilberPink.CMHeightGrade
import ZilberPink.CompactCounts.Tangent
import ZilberPink.ComparisonAdjointDerivative
import ZilberPink.ModelConjugation.Directions
import ZilberPink.ZFFreeze

/-! # Scaled flag secants in a fixed marking -/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section

open GradeProjection Matrix
open scoped Matrix.Norms.Elementwise

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r)
  {x : B.X} {g : Vec d → B.X} {F : Vec d → Mat r}

def velocity (x : B.X) (F : Vec d → Mat r) : Vec d →ₗ[ℂ] Mat r :=
  (bracket (grade V.weight V.label (V.H x x))).comp (frameDerivative F)

private theorem parabolic_change {a : Fin r → ℤ} {A T X : Mat r} (hA : A.det ≠ 0)
    (hT : T.det ≠ 0) (hx : X ∈ parabolicSpace a T) :
    A*T⁻¹*X*T*A⁻¹ ∈ parabolicSpace a A := by
  have hu := isUnit_iff_ne_zero.mpr hA
  apply (lowerCoordinates_eq_zero_iff a A _ hu).mp
  have h := (lowerCoordinates_eq_zero_iff a T _ (isUnit_iff_ne_zero.mpr hT)).mpr hx
  funext ij
  change (A⁻¹*(A*T⁻¹*X*T*A⁻¹)*A) _ _ = _
  simp only [mul_assoc,A.nonsing_inv_mul hu,mul_one]
  rw [← mul_assoc A⁻¹ A,A.nonsing_inv_mul hu,one_mul,← mul_assoc]
  exact congrFun h ij

/-- Pull the moving grading back along the holomorphic frame before
subtracting it. The grading itself need only be continuous. -/
theorem velocity_secants {I : Type*} {l : Filter I} {t : I → Vec d} {c : I → ℂ}
    {v : Vec d} (hg : B.M.Plot g) (h₀ : g 0 = x)
    (hF : HorizontalFrame V.label (V.H x ∘ g) F) (ht : Tendsto t l (𝓝 0))
    (hv : Tendsto (fun i => c i • t i) l (𝓝 v)) :
    ∃ u : I → Mat r, Tendsto u l (𝓝 (velocity V x F v)) ∧
      ∀ᶠ i in l, u i + c i • grade V.weight V.label (V.H x (g (t i))) ∈
        parabolicSpace V.label (V.H x x) := by
  subst x
  let q (w) := grade V.weight V.label (V.H (g 0) (g w))
  have hq : ContinuousAt q 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (V.grade_analyticAt hg (V.covers _) i j).continuousAt
  let A := F 0
  have hA : A.det ≠ 0 := hF.flags.self_of_nhds.1
  have hu := isUnit_iff_ne_zero.mpr hA
  have hi : ContinuousAt (fun w => (F w)⁻¹) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (analytic_inverse_frame hF.analytic hA i j).continuousAt
  let dF := fun i => c i • (F (t i)-A)
  have hd : Tendsto dF l (𝓝 (tangent F v)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact scaled_fderiv (hF.analytic i j).differentiableAt ht (by simpa only [sub_zero] using hv)
  let U := fun i => A*(F (t i))⁻¹
  let D := fun i => dF i*A⁻¹
  have hU : Tendsto U l (𝓝 1) := by
    rw [← A.mul_nonsing_inv hu]
    exact tendsto_const_nhds.mul (hi.tendsto.comp ht)
  have hD : Tendsto D l (𝓝 (frameDerivative F v)) := by
    rw [frameDerivative_apply]
    exact hd.mul tendsto_const_nhds
  let u := fun i => U i * (q (t i)*D i - D i*q (t i))
  have hm := hq.tendsto.comp ht
  refine ⟨u,?_,?_⟩
  · change Tendsto u l (𝓝 (q 0*frameDerivative F v - frameDerivative F v*q 0))
    simpa only [one_mul,Function.comp_apply] using hU.mul ((hm.mul hD).sub (hD.mul hm))
  filter_upwards [ht.eventually hF.flags,ht.eventually
    (hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0))))] with i hT hy
  let T := F (t i)
  have htu : IsUnit T.det := isUnit_iff_ne_zero.mpr hT.1
  have hx : q (t i) ∈ parabolicSpace V.label T := by
    rw [parabolicSpace_eq_of_step_eq hT.2]
    exact EndHodge.parabolic_of_commute_grade (V.polarized _ _ hy).basis _ rfl
  have he : u i + c i • q (t i) = c i • (A*T⁻¹*q (t i)*T*A⁻¹) := by
    have heq : U i * (T*A⁻¹) = 1 := by
      change (A*T⁻¹)*(T*A⁻¹)=1
      rw [mul_assoc,← mul_assoc T⁻¹,T.nonsing_inv_mul htu,one_mul,A.mul_nonsing_inv hu]
    have hd' : D i = c i • (T*A⁻¹-1) := by
      change (c i • (T-A))*A⁻¹ = _
      rw [smul_mul_assoc,sub_mul,A.mul_nonsing_inv hu]
    dsimp only [u]
    rw [hd',mul_smul_comm,smul_mul_assoc,← smul_sub,mul_smul_comm,← smul_add]
    congr 1
    simp only [mul_sub,sub_mul,mul_one,one_mul]
    rw [← mul_assoc (U i) (T*A⁻¹),heq,one_mul]
    change _ = U i*q (t i)*T*A⁻¹
    simp only [mul_assoc]
    abel
  have hp := parabolic_change hA hT.1 hx
  rw [parabolicSpace_eq_of_step_eq hF.flags.self_of_nhds.2] at hp
  rw [he]
  exact (parabolicSpace _ _).smul_mem _ hp

theorem velocity_mem {I : Type*} {l : Filter I} [l.NeBot] {t : I → Vec d} {c : I → ℂ}
    {v : Vec d} (hg : B.M.Plot g) (h₀ : g 0 = x)
    (hF : HorizontalFrame V.label (V.H x ∘ g) F) (ht : Tendsto t l (𝓝 0))
    (hv : Tendsto (fun i => c i • t i) l (𝓝 v))
    {G : Set (Mat r)} (hG : RationalGroup G)
    (hm : ∀ᶠ i in l, V.markedGroup x (g (t i)) ⊆ G) :
    velocity V x F v ∈ parabolicSpace V.label (V.H x x) ⊔ lieSpace hG := by
  let P := parabolicSpace V.label (V.H x x) ⊔ lieSpace hG
  obtain ⟨u,hu,hv'⟩ := velocity_secants V hg h₀ hF ht hv
  refine P.closed_of_finiteDimensional.mem_of_tendsto hu ?_
  have hx : g 0 ∈ V.patch x := h₀.symm ▸ V.covers x
  filter_upwards [hv',hm,ht.eventually (hg.eventually_of_near (V.openPatch _ _ hx))] with i hi hi' hy
  have h := lieSpace_mono (V.markedGroup_rational hy) hG hi'
    (grade_mem_lie _ _ _ (V.polarized _ _ hy).basis)
  exact P.add_mem_iff_left (P.smul_mem (c i) (Submodule.mem_sup_right h)) |>.mp
    (Submodule.mem_sup_left hi)

end
end ZilberPink.Coordinates.ModelConjugation

/-! ## Flag velocities transverse to the diagonal -/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section

open GradeProjection HodgeSum Module
open scoped Matrix.Norms.Elementwise
open private RegularHom.blockLinear from ZilberPink.ComparisonAdjointDerivative

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {x : B.X}
  {g : Vec d → B.X} {F : Vec d → Mat r}

local notation "W" => V.productSum V rfl
local notation "z" => ProjectiveModel.Product.mk x x
local notation "Q" => parabolicSpace (Variation.label W) (Variation.H W z z)

-- In the product sum the summand from the second factor comes first.
private def pairVelocity (x : B.X) (F : Vec d → Mat r) :
    Vec d × Vec d →ₗ[ℂ] Mat (r+r) :=
  RegularHom.blockLinear.comp (((velocity V x F).prodMap (velocity V x F)).comp
    (LinearEquiv.prodComm ℂ (Vec d) (Vec d)).toLinearMap)

private theorem pair_mem (hg : B.M.Plot g) (h₀ : g 0 = x)
    (hF : HorizontalFrame V.label (V.H x ∘ g) F)
    {G : Set (Mat (r+r))} (hG : RationalGroup G) {v : Vec d × Vec d}
    (hv : v ∈ tangentConeAt ℂ
      {t : Vec d × Vec d | (W).markedGroup z ⟨g t.1,g t.2⟩ ⊆ G} 0) :
    pairVelocity V x F v ∈ Q ⊔ lieSpace hG := by
  obtain ⟨I,l,hl,c,t,ht,hm,hv⟩ := exists_fun_of_mem_tangentConeAt hv
  haveI := hl
  simp only [zero_add,mem_setOf_eq] at hm
  obtain ⟨a,ha,ha'⟩ := velocity_secants V hg h₀ hF ht.fst_nhds hv.fst_nhds
  obtain ⟨b,hb,hb'⟩ := velocity_secants V hg h₀ hF ht.snd_nhds hv.snd_nhds
  let L := RegularHom.blockLinear (r := r) (s := r)
  let R := Q ⊔ lieSpace hG
  let q (t : Vec d) := grade V.weight V.label (V.H x (g t))
  have ht' : Tendsto (fun i => L (b i,a i)) l (𝓝 (pairVelocity V x F v)) :=
    (L.continuous_of_finiteDimensional.tendsto _).comp (hb.prodMk_nhds ha)
  refine R.closed_of_finiteDimensional.mem_of_tendsto ht' ?_
  have hx : g 0 ∈ V.patch x := h₀.symm ▸ V.covers x
  have hp := hg.eventually_of_near (V.openPatch _ _ hx)
  filter_upwards [ha',hb',hm,ht.fst_nhds.eventually hp,ht.snd_nhds.eventually hp]
    with i ai bi hi hu hw
  let y : (B.product B).X := ⟨g (t i).1,g (t i).2⟩
  have hy : y ∈ (W).patch z := ⟨hw,hu⟩
  have hh : L (q (t i).2,q (t i).1) ∈ lieSpace hG := by
    have hl := lieSpace_mono ((W).markedGroup_rational hy) hG hi
      (grade_mem_lie _ _ _ ((W).polarized _ _ hy).basis)
    change grade V.weight (Fin.append V.label V.label)
      (block (V.H x (g (t i).2)) (V.H x (g (t i).1))) ∈ lieSpace hG at hl
    rwa [Legendre.CM.grade_block _ _ _ (V.polarized _ _ hw).basis (V.polarized _ _ hu).basis] at hl
  have h : L (b i,a i) + c i • L (q (t i).2,q (t i).1) ∈ Q := by
    rw [← map_smul,← map_add]
    exact (block_mem_parabolic _ _ _ _ _ _).mpr ⟨bi,ai⟩
  exact (R.add_mem_iff_left (R.smul_mem (c i) (Submodule.mem_sup_right hh))).mp
    (Submodule.mem_sup_left h)

private theorem velocity_zero (h₀ : g 0 = x) (hF : HorizontalFrame V.label (V.H x ∘ g) F)
    {v : Vec d} (h : velocity V x F v ∈ parabolicSpace V.label (V.H x x)) :
    flagDerivative V.label F v = 0 := by
  have ha := hF.flags.self_of_nhds
  have he : parabolicSpace V.label (F 0) = parabolicSpace V.label (V.H x x) :=
    parabolicSpace_eq_of_step_eq (by simpa only [Function.comp_apply,h₀] using ha.2)
  have hp := (bracket_mem_parabolic_iff V.weight V.label (V.polarized x x (V.covers x)).basis
    (frameDerivative F v)).mp h
  rw [← he] at hp
  have hh := (lowerCoordinates_eq_zero_iff _ _ _ (isUnit_iff_ne_zero.mpr ha.1)).mpr hp
  change lowerCoordinates V.label (F 0) (tangent F v * (F 0)⁻¹) = 0 at hh
  rwa [lowerCoordinates_tangent ha.1] at hh

private theorem pair_collision (h₀ : g 0 = x) (hF : HorizontalFrame V.label (V.H x ∘ g) F)
    {v : Vec d × Vec d} {T : Mat (r+r)}
    (hT : T ∈ (W).pointLieSpace z) (hv : pairVelocity V x F v - T ∈ Q) :
    flagDerivative V.label F (v.1 - v.2) = 0 := by
  have he := V.directSum_lie_block V rfl x hT
  have ht := equal_projections (V.polarized x x (V.covers x)).basis hT
  rw [ht] at he
  let A := (projRight r r).l T
  change block (velocity V x F v.2) (velocity V x F v.1) - T ∈ Q at hv
  rw [he,block_sub] at hv
  obtain ⟨h2,h1⟩ := (block_mem_parabolic _ _ _ _ _ _).mp hv
  apply velocity_zero V h₀ hF
  rw [map_sub,show velocity V x F v.1 - velocity V x F v.2 =
    (velocity V x F v.1 - A) - (velocity V x F v.2 - A) by abel]
  exact (parabolicSpace _ _).sub_mem h1 h2

/-- A full-dimensional space of secants transverse to the diagonal exhausts the
allowed filtered rank. The rational group may depend on the direction. -/
theorem square_rank_zero {k : ℕ} (L : B.M.ImmersedPlot (whole B.X) x d) (F : Vec d → Mat r)
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hfr : flagRank V.label F = k)
    (S : Submodule ℂ (Vec d × Vec d)) (hS : finrank ℂ S = d)
    (ht : ∀ v ∈ S, v.1 = v.2 → v = 0)
    (hc : ∀ v ∈ S, ∃ (G : Set (Mat (r+r))) (hG : RationalGroup G),
      (W).markedGroup z z ⊆ G ∧ Filtered.rank Q (lieSpace hG) ≤ k ∧
      v ∈ tangentConeAt ℂ {t : Vec d × Vec d | (W).markedGroup z ⟨L.g t.1,L.g t.2⟩ ⊆ G} 0) :
    V.pointOrbitRank x = 0 := by
  let P := Q
  let I : Set (Set (Mat (r+r))) := {G | ∃ hG : RationalGroup G,
    (W).markedGroup z z ⊆ G ∧ Filtered.rank P (lieSpace hG) ≤ k}
  haveI : Countable I := ((countable_rationalGroups (r+r)).mono (show I ⊆ _ from
    fun _ hg => hg.choose)).to_subtype
  let A := (pairVelocity V x F).comp S.subtype
  let U := (W).pointLieSpace z
  let T (i : I) := (P ⊔ lieSpace i.property.choose).comap A
  have hcover : ⋃ i : I, (T i : Set S) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨G,hG,h₀,hr,hv⟩ := hc _ v.property
    exact mem_iUnion.mpr ⟨⟨G,hG,h₀,hr⟩,pair_mem V L.plot L.center hF hG hv⟩
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i : I => (T i).closed_of_finiteDimensional) hcover
  have he := (T i).eq_top_of_nonempty_interior' hi
  let R := lieSpace i.property.choose
  have hUR : U ≤ R := lieSpace_mono ((W).markedGroup_rational ((W).covers z)) _ i.property.choose_spec.1
  -- Quotient by both the stabilizer and the repeated point Lie algebra.
  let H := U ⊔ P
  let E := H.mkQ.comp A
  have hER : E.range ≤ R.map H.mkQ := by
    rintro _ ⟨v,rfl⟩
    have hh : v ∈ T i := by rw [he]; exact trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp (show A v ∈ P ⊔ R from hh)
    refine ⟨b,hb,?_⟩
    change H.mkQ b = H.mkQ (A v)
    have hz : H.mkQ a = 0 := by
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      exact Submodule.mem_sup_right ha
    rw [← hab,map_add,hz,zero_add]
  let D : S →ₗ[ℂ] Vec d :=
    (LinearMap.fst ℂ (Vec d) (Vec d) - LinearMap.snd ℂ (Vec d) (Vec d)).comp S.subtype
  have hD : Function.Injective D := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    fun v hv => Subtype.ext (ht v.val v.property (sub_eq_zero.mp hv)))
  have hD' : D.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hD,hS]
    simp [Vec]
  let J := (flagDerivative V.label F).comp D
  have hJ : finrank ℂ J.range = k := by
    rw [show J = _ from rfl,LinearMap.range_comp,hD',Submodule.map_top]
    exact hfr
  have hker : E.ker ≤ J.ker := by
    intro v hv
    change H.mkQ (A v) = 0 at hv
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hv
    obtain ⟨X,hX,p,hp,hv⟩ := Submodule.mem_sup.mp hv
    apply pair_collision V L.center hF hX
    change A v - X ∈ P
    rwa [← hv,add_sub_cancel_left]
  have hlow : (k:ℤ) ≤ Filtered.rank H R := by
    rw [GraphTangent.rank_eq_finrank_map]
    have h₁ := E.finrank_range_add_finrank_ker
    have h₂ := J.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hker
    have h₄ := Submodule.finrank_mono hER
    omega
  have heq : Filtered.rank H R + Filtered.rank P U = Filtered.rank P R := by
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U P
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq R P
    have h₃ := Submodule.finrank_sup_add_finrank_inf_eq R (U ⊔ P)
    rw [← sup_assoc,sup_eq_left.mpr hUR] at h₃
    unfold H Filtered.rank
    omega
  rw [← V.frozenPair_point x]
  change Filtered.rank P U = 0
  have hhigh : Filtered.rank P R ≤ (k:ℤ) := i.property.choose_spec.2
  have hpos := Filtered.rank_nonneg P U
  omega

end
end ZilberPink.Coordinates.ModelConjugation
