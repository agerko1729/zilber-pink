import ZilberPink.CMOrbitDensity
import ZilberPink.FFAxes
import ZilberPink.FlagOrbit
import ZilberPink.LiftPairIntegral
import ZilberPink.MarkedFlagSteps
import ZilberPink.PointRealizationPair
import ZilberPink.PolarizedOrbit
import ZilberPink.RealOrbitRegular

/-!
# Projections of a joint Hodge orbit
-/

/-!
## Lifting a real Hodge group element to the joint group

Surjectivity on Lie algebras lifts small real elements by exponentiation.
The subgroup of elements that lift therefore contains the identity component.
-/

namespace ZilberPink.Coordinates.HodgeSum

open Set Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {P : Matrix (Fin s) (Fin s) ℚ}
    {B : Mat r} {C : Mat s}

theorem compatible_left (hB : Polarized w a Q B) (hC : Polarized w b P C) :
    (projLeft r s).Compatible w (Fin.append a b) (block B C) a B := by
  intro z _
  rw [torus_block w a b hB.basis hC.basis]
  exact project_left _ _

theorem compatible_right (hB : Polarized w a Q B) (hC : Polarized w b P C) :
    (projRight r s).Compatible w (Fin.append a b) (block B C) b C := by
  intro z _
  rw [torus_block w a b hB.basis hC.basis]
  exact project_right _ _

theorem exp_block (X : Mat r) (Y : Mat s) : exp (block X Y) = block (exp X) (exp Y) := by
  let f : Mat r × Mat s →+* Mat (r+s) :=
    { toFun := fun t => block t.1 t.2
      map_one' := block_one
      map_mul' := fun t u => (block_mul t.1 t.2 u.1 u.2).symm
      map_zero' := by
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
      map_add' := by
        intro t u
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp }
  have hc : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun t : Mat r × Mat s => block t.1 t.2 i j)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [block_ll, block_lr, block_rl, block_rr] <;> fun_prop
  have h := map_exp f hc (X,Y)
  change block (exp (X,Y)).1 (exp (X,Y)).2 = _ at h
  exact h.symm.trans (congrArg₂ block (Prod.fst_exp (X,Y)) (Prod.snd_exp (X,Y)))

local notation "G" => pointGroup w a B
local notation "H" => pointGroup w b C
local notation "J" => pointGroup w (Fin.append a b) (block B C)

private theorem lift_exp (hB : Polarized w a Q B) (hC : Polarized w b P C)
    {X : Mat r} (hX : X ∈ realLieSpace (rational_pointGroup w a B hB.basis)) :
    ∃ S ∈ realIdentityGroup H, block (exp X) S ∈ realIdentityGroup J := by
  have hu : (block B C).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hB.basis hC.basis
  have hJ := rational_pointGroup w (Fin.append a b) (block B C) hu
  have hH := rational_pointGroup w b C hC.basis
  have hl := compatible_left hB hC
  have hr := compatible_right hB hC
  have hi : X ∈ (projLeft r s).l '' lie J := by rw [hl.image_lie hu hB.basis]; exact hX.1
  obtain ⟨T,hT,he⟩ := hi
  let Y := (projRight r s).l T
  have ht : T = block X Y := by
    rw [← he]
    exact eq_block_of_respects (hl.respects_lie hu hT) (hr.respects_lie hu hT)
  let c := starRingEnd ℂ
  let Z := (2:ℂ)⁻¹ • (Y + Y.map c)
  have hz : Z.map c = Z := by ext i j; simp [Z,c,add_comm,map_ofNat]
  have hM : block X Z ∈ lieSpace hJ := by
    have h := (lieSpace hJ).smul_mem (2:ℂ)⁻¹
      ((lieSpace hJ).add_mem hT (hJ.map_mem_lie starRingAut hT))
    change (2:ℂ)⁻¹ • (T + T.map c) ∈ lieSpace hJ at h
    rw [ht, block_map, hX.2] at h
    convert h using 1
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [Z] <;> ring
  have hZ : Z ∈ lie H := by
    rw [←hr.image_lie hu hC.basis]
    exact ⟨_,hM,(projRight _ _).l_eq (project_right _ _)⟩
  refine ⟨exp Z,hH.exp_mem_realIdentityGroup ⟨hZ,hz⟩,?_⟩
  rw [←exp_block]
  exact hJ.exp_mem_realIdentityGroup ⟨hM, by rw [block_map,hX.2,hz]⟩

/-- Real identity-component projection is surjective, even when
the two Hodge structures have common factors. -/
theorem exists_joint_real (hB : Polarized w a Q B) (hC : Polarized w b P C)
    {R : Mat r} (hR : R ∈ realIdentityGroup G) :
    ∃ S ∈ realIdentityGroup H, block R S ∈ realIdentityGroup J := by
  have hG := rational_pointGroup w a B hB.basis
  have hH := rational_pointGroup w b C hC.basis
  have hu : (block B C).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hB.basis hC.basis
  have hJ := rational_pointGroup w (Fin.append a b) (block B C) hu
  let K := realIdentityGroup G
  let F := fun T : Mat r => ∃ S ∈ realIdentityGroup H, block T S ∈ realIdentityGroup J
  have h₁ : F 1 := ⟨1,hH.one_mem_realIdentityGroup,by rw [block_one]; exact hJ.one_mem_realIdentityGroup⟩
  have hm {T U : Mat r} (h : F T) (k : F U) : F (T * U) := by
    obtain ⟨S,hS,hs⟩ := h
    obtain ⟨V,hV,hv⟩ := k
    exact ⟨S*V,hH.mul_mem_realIdentityGroup hS hV,(block_mul T S U V) ▸ hJ.mul_mem_realIdentityGroup hs hv⟩
  have hi {T : Mat r} (ht : T ∈ K) (h : F T) : F T⁻¹ := by
    obtain ⟨S,hS,hs⟩ := h
    refine ⟨S⁻¹,hH.inv_mem_realIdentityGroup hS,?_⟩
    rw [←block_inv (hG.det_ne (realIdentityGroup_subset ht)) (hH.det_ne (realIdentityGroup_subset hS))]
    exact hJ.inv_mem_realIdentityGroup hs
  obtain ⟨L,_,_,he⟩ := RationalOrbit.real_exp_chart hG
  letI : PreconnectedSpace K := Subtype.preconnectedSpace hG.isPathConnected_realIdentityGroup.isConnected.isPreconnected
  have hc : IsLocallyConstant (fun T : K => F T.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun T => ?_
    have hT := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset T.property))
    have ht : Tendsto (fun U : K => T.val⁻¹ * U.val) (𝓝 T) (𝓝 1) :=
      T.val.nonsing_inv_mul hT ▸ (continuous_const.mul continuous_subtype_val).tendsto T
    filter_upwards [ht.eventually he] with U hU
    let V := T.val⁻¹ * U.val
    have hv : V ∈ K := hG.mul_mem_realIdentityGroup (hG.inv_mem_realIdentityGroup T.property) U.property
    have hh : exp (L V).val = V := hU hv
    have hf : F V := hh ▸ lift_exp hB hC (L V).property
    have h' : T.val * V = U.val := by simp [V,←mul_assoc,T.val.mul_nonsing_inv hT]
    refine propext ⟨fun h => ?_,fun h => h' ▸ hm h hf⟩
    have k := hm h (hi hv hf)
    rwa [←h',mul_assoc,V.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hv))),mul_one] at k
  exact (hc.apply_eq_of_preconnectedSpace ⟨1,hG.one_mem_realIdentityGroup⟩ ⟨R,hR⟩).mp h₁

end
end ZilberPink.Coordinates.HodgeSum

/-!
## Analytic lifting in a joint Mumford–Tate orbit

A lower gauge represents the first flag by a complex group element
near the identity. A holomorphic section of the first projection
lifts this element to the joint group. Near the identity its flag
belongs to the orbit of the real identity component.
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {r s d : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {P : Matrix (Fin s) (Fin s) ℚ}
    {B R : Mat r} {C S : Mat s}

open scoped Matrix.Norms.Frobenius in
private theorem eventually_real_flag {G : Set (Mat r)} (hG : RationalGroup G)
    (hB : Polarized w a Q B) (ht : hodgeTorus w a B ⊆ G) :
    ∀ᶠ X in 𝓝 (1 : Mat r), X ∈ G → X * B ∈ orbitFrames a (realIdentityGroup G) B := by
  obtain ⟨L,ha,h₀,he⟩ := hG.exists_local_exp
  have h : Tendsto L (𝓝 1) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [h.eventually (hG.eventually_exp_real_orbit hB ht),he] with X hx hk hX
  rwa [hk hX] at hx

open scoped Matrix.Norms.Elementwise

private theorem analytic_group_lift (hB : Polarized w a Q B)
    {F : Vec d → Mat r} (hf : AnalyticAt ℂ F 0) (h₀ : F 0 = B)
    (hm : ∀ᶠ t in 𝓝 0, ∃ A ∈ pointGroup w a B, ∀ p, step a (F t) p = step a (A * B) p) :
    ∃ L : Vec d → Mat r, AnalyticAt ℂ L 0 ∧ L 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, L t ∈ pointGroup w a B ∧ ∀ p, step a (F t) p = step a (L t * B) p := by
  have hG := rational_pointGroup w a B hB.basis
  let K := LowerGauge.sliceCoordinates a B ∘ F
  have hk : AnalyticAt ℂ K 0 := (LowerGauge.analytic_sliceCoordinates a hB.basis).comp_of_eq hf h₀
  have hk₀ : K 0 = 1 := by rw [show K 0 = LowerGauge.sliceCoordinates a B (F 0) from rfl,
    h₀, LowerGauge.sliceCoordinates_self a hB.basis]
  let L := fun t => B * K t * B⁻¹
  have ha : AnalyticAt ℂ L 0 :=
    ((LinearMap.toContinuousLinearMap (sandwich B B⁻¹)).analyticAt _).comp hk
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  refine ⟨L,ha,by simp only [L,hk₀,mul_one,B.mul_nonsing_inv hu],?_⟩
  have h : Tendsto F (𝓝 0) (𝓝 B) := h₀ ▸ hf.continuousAt.tendsto
  filter_upwards [hm,h.eventually (LowerGauge.eventually_sliceCoordinates a hB.basis)] with t hm he
  obtain ⟨A,hA,hsteps⟩ := hm
  obtain ⟨hd,hl,hk⟩ := he
  have hv := isUnit_iff_ne_zero.mpr hd
  have hh := hG.lower_gauge_mem_of_orbit hB (torus_le_pointGroup w a B)
    ((K t).isUnit_nonsing_inv_det hv).ne_zero (LowerGauge.inv_lower hd hl) hA
    (by rw [(K t).nonsing_inv_nonsing_inv hv]; exact fun p => (hk p).trans (hsteps p))
  have hi := hG.inv_mem hh
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,B.nonsing_inv_nonsing_inv hu,
    (K t).nonsing_inv_nonsing_inv hv,←mul_assoc] at hi
  refine ⟨hi, fun p => ?_⟩
  rw [show L t = B * K t * B⁻¹ from rfl, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  exact (hk p).symm

theorem MTQuotient.Compatible.maps_real {M : MTQuotient r s}
    (h : M.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    MapsTo M.l (realIdentityGroup (pointGroup w a B)) (realIdentityGroup (pointGroup w b C)) := by
  intro T ht
  have hj := JoinedIn.map ht M.l.continuous_of_finiteDimensional
  rw [M.l_one] at hj
  refine hj.mono ?_
  rintro _ ⟨A,⟨ha,he⟩,rfl⟩
  exact ⟨h.maps_pointGroup hB hC ha, (M.l_map (starRingAut (R:=ℂ)) A).symm.trans (congrArg M.l he)⟩

namespace HodgeSum

private theorem step_split {p : ℤ}
    (h : step (Fin.append a b) (block B C) p = step (Fin.append a b) (block R S) p) :
    step a B p = step a R p ∧ step b C p = step b S p := by
  have hz {k : ℕ} (c : Fin k → ℤ) (D : Mat k) : (0 : Vec k) ∈ step c D p :=
    ⟨0, fun _ _ => rfl, Matrix.mulVec_zero _⟩
  constructor
  · ext v
    have he := iff_of_eq (congrArg (fun T : Set (Vec (r+s)) => Fin.append v (0 : Vec s) ∈ T) h)
    simpa only [mem_step,left_append,right_append,hz,and_true] using he
  ext v
  have he := iff_of_eq (congrArg (fun T : Set (Vec (r+s)) => Fin.append (0 : Vec r) v ∈ T) h)
  simpa only [mem_step,left_append,right_append,hz,true_and] using he

variable (hB : Polarized w a Q B) (hC : Polarized w b P C)
include hB hC
local notation "J" => pointGroup w (Fin.append a b) (block B C)

theorem joint_real_mem (hRS : block R S ∈ realIdentityGroup J) :
    R ∈ realIdentityGroup (pointGroup w a B) ∧ S ∈ realIdentityGroup (pointGroup w b C) := by
  have h := (compatible_left hB hC).maps_real (hB.block hC).basis hB.basis hRS
  have k := (compatible_right hB hC).maps_real (hB.block hC).basis hC.basis hRS
  rw [(projLeft r s).l_eq (project_left R S)] at h
  rw [(projRight r s).l_eq (project_right R S)] at k
  exact ⟨h,k⟩

private theorem local_joint_section :
    ∃ L : Mat r → Mat s, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ X in 𝓝 1, X ∈ pointGroup w a B → (L X).det ≠ 0 ∧
        ∃ R' S', block R' S' ∈ realIdentityGroup J ∧
          (∀ p, step a (X * B) p = step a (R' * B) p) ∧
          (∀ p, step b (L X * C) p = step b (S' * C) p) := by
  have hf := hB.block hC
  have hJ := rational_pointGroup w (Fin.append a b) (block B C) hf.basis
  have hl := compatible_left hB hC
  have hr := compatible_right hB hC
  let U := projLeft r s
  let V := projRight r s
  have hj (T : Mat (r+s)) (ht : T ∈ J) : T = block (U.l T) (V.l T) :=
    eq_block_of_respects (hl.respects_pointGroup hf.basis ht) (hr.respects_pointGroup hf.basis ht)
  obtain ⟨f,ha,h₀,he⟩ := hl.exists_pointGroup_lift hf.basis hB.basis
  let L := V.l ∘ f
  have hL : AnalyticAt ℂ L 1 := ((LinearMap.toContinuousLinearMap V.l).analyticAt _).comp ha
  refine ⟨L,hL,(congrArg V.l h₀).trans V.l_one,?_⟩
  have ht : Tendsto f (𝓝 1) (𝓝 1) := h₀ ▸ ha.continuousAt.tendsto
  filter_upwards [he,ht.eventually (eventually_real_flag hJ hf (torus_le_pointGroup ..))]
    with X hx ho hX
  obtain ⟨hm,hh⟩ := hx hX
  obtain ⟨_,T,hT,hs⟩ := ho hm
  have heq : f X = block X (L X) := (hj _ hm).trans (congrArg (fun A => block A (L X)) hh)
  have heT := hj T (realIdentityGroup_subset hT)
  have hd := V.l_det_ne (hr.respects_pointGroup hf.basis hm) (hJ.det_ne hm)
  rw [heq,heT,block_mul,block_mul] at hs
  exact ⟨hd,U.l T,V.l T,heT ▸ hT,fun p => (step_split (hs p)).1,fun p => (step_split (hs p)).2⟩

/-- The second frame varies holomorphically and has the prescribed central value.
The joint real representative is chosen separately at each point. -/
theorem lift_joint_plot {F : Vec d → Mat r}
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hm : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup (pointGroup w a B)) B)
    (hRS : block R S ∈ realIdentityGroup J) (h₀ : ∀ p, step a (F 0) p = step a (R * B) p) :
    ∃ D : Vec d → Mat s, (∀ i j, AnalyticAt ℂ (fun t => D t i j) 0) ∧ D 0 = S * C ∧
      ∀ᶠ t in 𝓝 0, (D t).det ≠ 0 ∧ ∃ R' S', block R' S' ∈ realIdentityGroup J ∧
        (∀ p, step a (F t) p = step a (R' * B) p) ∧ (∀ p, step b (D t) p = step b (S' * C) p) := by
  have hG := rational_pointGroup w a B hB.basis
  have hJ := rational_pointGroup w (Fin.append a b) (block B C) (hB.block hC).basis
  obtain ⟨hR,hS⟩ := joint_real_mem hB hC hRS
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hR))
  have hv := isUnit_iff_ne_zero.mpr hm.self_of_nhds.1
  have hs := (rational_pointGroup w b C hC.basis).det_ne (realIdentityGroup_subset hS)
  let U := fun t => R⁻¹ * F t * ((F 0)⁻¹ * (R * B))
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hf i)
  have hU : AnalyticAt ℂ U 0 :=
    ((LinearMap.toContinuousLinearMap (sandwich R⁻¹ ((F 0)⁻¹ * (R * B)))).analyticAt _).comp ha
  have hU₀ : U 0 = B := by
    simp only [U, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hv,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have he (t : Vec d) (p : ℤ) : step a (U t) p = step a (R⁻¹ * F t) p := by
    unfold U
    rw [←mul_assoc,step_mul_congr _ (h₀ p).symm,Matrix.nonsing_inv_mul_cancel_right _ _ hv]
  have hmem : ∀ᶠ t in 𝓝 0, ∃ A ∈ pointGroup w a B, ∀ p, step a (U t) p = step a (A * B) p := by
    filter_upwards [hm] with t ht
    obtain ⟨_,A,hA,hf⟩ := ht
    refine ⟨R⁻¹ * A,realIdentityGroup_subset (hG.mul_mem_realIdentityGroup (hG.inv_mem_realIdentityGroup hR) hA),?_⟩
    exact fun p => by rw [he,step_mul_congr _ (hf p),mul_assoc]
  obtain ⟨X,hX,hX₀,hg⟩ := analytic_group_lift hB hU hU₀ hmem
  obtain ⟨L,hL,hL₀,hj⟩ := local_joint_section hB hC
  let D := fun t => S * L (X t) * C
  have hd : AnalyticAt ℂ D 0 :=
    ((LinearMap.toContinuousLinearMap (sandwich S C)).analyticAt _).comp (hL.comp_of_eq hX hX₀)
  refine ⟨D,fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hd i),by simp [D,hX₀,hL₀],?_⟩
  have hx : Tendsto X (𝓝 0) (𝓝 1) := hX₀ ▸ hX.continuousAt.tendsto
  filter_upwards [hg,hx.eventually hj] with t hg ht
  obtain ⟨hdet,A,E,hh,h₁,h₂⟩ := ht hg.1
  refine ⟨by simp only [D,Matrix.det_mul];exact mul_ne_zero (mul_ne_zero hs hdet) hC.basis,
    R * A,S * E,?_,?_,?_⟩
  · rw [←block_mul]
    exact hJ.mul_mem_realIdentityGroup hRS hh
  · intro p
    have hp := step_mul_congr R ((he t p).symm.trans ((hg.2 p).trans (h₁ p)))
    rwa [Matrix.mul_nonsing_inv_cancel_left _ _ hu,←mul_assoc] at hp
  intro p
  simp only [D,mul_assoc]
  exact step_mul_congr S (h₂ p)

end HodgeSum
end
end ZilberPink.Coordinates

/-!
## Orbit matches along a joint real orbit

The kernel of the second projection on the joint point Lie algebra
preserves the filtration at a match. This persists along the joint
orbit, even at flags where the point group becomes smaller.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Set HodgeSum
noncomputable section

private theorem kernel_translate {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {B D T : Mat r} (hB : Polarized w a Q B) (hD : Polarized w a Q' D)
    (hT : T ∈ realIdentityGroup (pointGroup w a B)) (e : RationalChange r)
    (hf : ∀ p, e.l.mulVec '' step a D p = step a (T * B) p)
    (P : MTQuotient r s) (ht : P.Respects T⁻¹) (he : P.Respects e.l)
    (hz : ∀ Z ∈ lie (pointGroup w a D), P.Respects Z)
    (h : lieSpace (rational_pointGroup w a B hB.basis) ⊓ P.l.ker ≤ parabolicSpace a B) :
    lieSpace (rational_pointGroup w a D hD.basis) ⊓ P.l.ker ≤ parabolicSpace a D := by
  rintro Z ⟨hZ,h₀⟩
  have hG := rational_pointGroup w a B hB.basis
  have hg := realIdentityGroup_subset hT
  have hU := isUnit_iff_ne_zero.mpr (hG.det_ne hg)
  have hp := hB.of_realIdentityGroup hT
  have hm := pointGroup_le_of_flag_orbit hG hB hp (torus_le_pointGroup w a B) hg
    (fun p => (columnSpace_mul T B _).symm)
  have hl : e.act Z ∈ lie (pointGroup w a B) :=
    e.maps_lie (fun _ hu => hm (e.maps_group (e.piece_image_of_step hD hp hf) hu)) hZ
  let Y := T⁻¹ * e.act Z * T
  have hi : sandwich T⁻¹ T 1 = 1 := by
    change T⁻¹ * 1 * T = 1
    rw [mul_one,T.nonsing_inv_mul hU]
  have hY : Y ∈ lie (pointGroup w a B) := hG.sandwich_lie (hG.inv_mem hg) hg hi hl
  have hK : P.l Y = 0 := by
    simp only [Y,RationalChange.act,mul_assoc,P.l_mul ht,P.l_mul he,P.l_mul (hz Z hZ),
      show P.l Z = 0 from h₀,zero_mul,mul_zero]
  have hP : Y ∈ parabolic a B := h ⟨hY,hK⟩
  have ha : e.act Z ∈ parabolic a (T * B) := by
    intro p v hv
    have hs : step a (T * B) p = T.mulVec '' step a B p := columnSpace_mul ..
    rw [hs] at hv ⊢
    obtain ⟨u,hu,rfl⟩ := hv
    refine ⟨Y.mulVec u,hP p u hu,?_⟩
    simp only [Matrix.mulVec_mulVec,Y,←mul_assoc,T.mul_nonsing_inv hU,one_mul]
  have hc := e.reverse.maps_parabolic (fun p => e.reverse_image (hf p)) ha
  rwa [e.reverse_act] at hc

/-- Matching is preserved by a joint real translation and independent
rational changes of marking on the two factors. -/
theorem OrbitMatch.of_joint_translate {A B : ModelObj} {w : ℤ}
    {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    {x u i : A.X} {y v j : B.X} {R : Mat V.r} {S : Mat W.r}
    (h : V.OrbitMatch W x y) (hu : u ∈ V.V.patch i) (hv : v ∈ W.V.patch j)
    (hT : block R S ∈ realIdentityGroup
      (pointGroup w (Fin.append V.V.label W.V.label) (block (V.V.H x x) (W.V.H y y))))
    (e : RationalChange V.r) (f : RationalChange W.r)
    (he : ∀ p, step V.V.label (e.l * V.V.H i u) p = step V.V.label (R * V.V.H x x) p)
    (hf : ∀ p, step W.V.label (f.l * W.V.H j v) p = step W.V.label (S * W.V.H y y) p) :
    V.OrbitMatch W u v := by
  let C := A.product B
  let z : C.X := ⟨x,y⟩
  let t : C.X := ⟨u,v⟩
  let k : C.X := ⟨i,j⟩
  let U : Variation C.M V.r := V.V.pullback (A.M.regular_fst B.M)
  let L : Variation C.M W.r := W.V.pullback (A.M.regular_snd B.M)
  have hw : U.weight = L.weight := V.weight.trans W.weight.symm
  let J := U.directSum L hw
  let P := projRight V.r W.r
  have hq {b c : C.X} (hc : c ∈ J.patch b) : J.ChartProjection L b b P.l c :=
    (show J.ChartQuotient L b b P c from
      ⟨hc,hc.2,U.directSum_compatible_right L hw hc⟩).projection hw
  have hz := J.covers z
  have ht : t ∈ J.patch k := ⟨hu,hv⟩
  have hone : J.chartLieSpace hz ⊓ P.l.ker ≤ parabolicSpace J.label (J.H z z) := by
    have h₀ := (hq hz).increment hz
    rw [show J.pointOrbitRank z = L.pointOrbitRank z from h,sub_self,Filtered.rank] at h₀
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega))
  let T := block R S
  let g := e.blockChange f
  have hG : T ∈ realIdentityGroup (pointGroup J.weight J.label (J.H z z)) := by
    rw [show J.weight = w from V.weight]
    exact hT
  have hF (p) : g.l.mulVec '' step J.label (J.H k t) p = step J.label (T * J.H z z) p := by
    rw [show g.l.mulVec '' step J.label (J.H k t) p = step J.label (g.l * J.H k t) p
      from (columnSpace_mul ..).symm]
    change step (Fin.append V.V.label W.V.label) (block e.l f.l * block (V.V.H i u) (W.V.H j v)) p =
      step (Fin.append V.V.label W.V.label) (block R S * block (V.V.H x x) (W.V.H y y)) p
    rw [block_mul,block_mul]
    ext l
    rw [mem_step,mem_step,he,hf]
  have hb := J.polarized z z hz
  have hd := J.polarized k t ht
  have h₁ : P.Respects T⁻¹ := (U.directSum_compatible_right L hw hz).respects_pointGroup hb.basis
    ((rational_pointGroup _ _ _ hb.basis).inv_mem (realIdentityGroup_subset hG))
  have h₂ : P.Respects g.l := by
    have hh : P.q * g.l = f.l * P.q := project_right e.l f.l
    rw [MTQuotient.Respects,P.l_eq hh,hh]
  have h₃ : J.chartLieSpace ht ⊓ P.l.ker ≤ parabolicSpace J.label (J.H k t) :=
    kernel_translate hb hd hG g hF P h₁ h₂
      (fun _ hZ => (U.directSum_compatible_right L hw ht).respects_lie hd.basis hZ) hone
  exact sub_eq_zero.mp (((hq ht).increment ht).trans (Filtered.rank_eq_zero_of_le h₃))

end
end ZilberPink.Coordinates.WeightedVariation
