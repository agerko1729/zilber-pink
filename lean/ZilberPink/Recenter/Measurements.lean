import ZilberPink.Recenter.Determinants
import ZilberPink.SpinConjugatePair
import ZilberPink.Recenter.JetFrames

/-!
# Infinitesimal measurements on the spans of determinant lines
-/

/-!
## Directional Taylor comparison of determinant lines

No continuity of a field automorphism is used. Polynomial
identities of analytic germs pass through their Taylor coefficients.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter Set HodgeMinors OrbitDescent.Jet
open scoped Topology
noncomputable section
variable {d r k : ℕ} {σ : ArithmeticAut} {f g u v : Vec d → ℂ}

structure RayPair (σ : ArithmeticAut) (f g : Vec d → ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  rays : ∀ (v : Vec d) n, σ (iteratedDeriv n (fun t : ℂ => f (t • v)) 0) =
    iteratedDeriv n (fun t : ℂ => g (t • (σ ∘ v))) 0

namespace RayPair

theorem line (h : RayPair σ f g) (v : Vec d) :
    GermPair σ (fun t : ℂ => f (t • v)) (fun t => g (t • (σ ∘ v))) :=
  ⟨along_analytic h.left v, along_analytic h.right _, h.rays v⟩

theorem const (σ : ArithmeticAut) (a : ℂ) : RayPair σ (fun _ : Vec d => a) (fun _ => σ a) :=
  ⟨analyticAt_const, analyticAt_const, fun _ => (GermPair.const σ a).derivatives⟩

theorem mul (p : RayPair σ f g) (q : RayPair σ u v) :
    RayPair σ (fun t => f t * u t) (fun t => g t * v t) :=
  ⟨p.left.mul q.left, p.right.mul q.right, fun x => ((p.line x).mul (q.line x)).derivatives⟩

theorem transfer (p : RayPair σ f g) (q : RayPair σ u v) (h : f =ᶠ[𝓝 0] u) : g =ᶠ[𝓝 0] v := by
  have hz : ∀ᶠ x in 𝓝 0, g x - v x = 0 := by
    apply germ_of_directions (p.right.sub q.right)
    intro w hw
    have he : σ ∘ w = w := funext fun i => σ.fix (hw i)
    have hp := ((p.line w).sub (q.line w)).zero_iff
    rw [he] at hp
    exact hp.mp (((along_tendsto w).eventually h).mono fun t ht => sub_eq_zero.mpr ht)
  exact hz.mono fun _ ht => sub_eq_zero.mp ht

variable {I : Type} {F G : I → Vec d → ℂ}

theorem sum (S : Finset I) (h : ∀ i ∈ S, RayPair σ (F i) (G i)) :
    RayPair σ (fun t => ∑ i ∈ S, F i t) (fun t => ∑ i ∈ S, G i t) := by
  refine ⟨Finset.analyticAt_fun_sum _ fun i hi => (h i hi).left,
    Finset.analyticAt_fun_sum _ fun i hi => (h i hi).right, fun w n => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => ((h i hi).line w).left.contDiffAt),
    iteratedDeriv_fun_sum (fun i hi => ((h i hi).line w).right.contDiffAt), map_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).rays w n

theorem prod (S : Finset I) (h : ∀ i ∈ S, RayPair σ (F i) (G i)) :
    RayPair σ (fun t => ∏ i ∈ S, F i t) (fun t => ∏ i ∈ S, G i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (d := d) σ 1
  | @insert i S hn ih =>
    simp only [Finset.prod_insert hn]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem linear [Fintype I] {J : Type} (B : Matrix J I ℂ) {F G : Vec d → I → ℂ}
    (h : ∀ i, RayPair σ (fun t => F t i) (fun t => G t i)) (i : J) :
    RayPair σ (fun t => B.mulVec (F t) i) (fun t => (B.map σ).mulVec (G t) i) :=
  sum _ fun j _ => (const σ (B i j)).mul (h j)

theorem minors {F G : Vec d → Mat r}
    (h : ∀ i j, RayPair σ (fun t => F t i j) (fun t => G t i j))
    (e s : Rows r k) : RayPair σ (fun t => wedge e (F t) s) (fun t => wedge e (G t) s) := by
  simp only [wedge, Plucker.minors, columns, det_apply', submatrix_apply, id_eq]
  refine sum _ fun π _ => ?_
  have hp := prod Finset.univ (fun i _ => h (s (π i)) (e i))
  simpa only [map_intCast] using (const σ ((Equiv.Perm.sign π : ℤ) : ℂ)).mul hp

end RayPair

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Finite coordinates for the linear span of a varying determinant line
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter Set HodgeMinors AffinePrincipal
open scoped Topology
noncomputable section
variable {d r k m : ℕ}
local notation "I" => Rows r k
local notation "T" => Rows r k → ℂ

/-- Full span of a vector-valued germ at the origin. -/
def SpansGerm (f : Vec d → Vec m) : Prop :=
  ∀ L : Submodule ℂ (Vec m), (∀ᶠ t in 𝓝 0, f t ∈ L) → L = ⊤

/-- The neighborhood works for all linear tests at once. -/
theorem SpansGerm.nearby {f : Vec d → Vec m} (h : SpansGerm f) (ha : AnalyticAt ℂ f 0) :
    ∀ᶠ t in 𝓝 0, SpansGerm (fun u => f (t + u)) := by
  obtain ⟨R, hR, hf⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds _ hR] with t ht L hL
  obtain ⟨N, hn⟩ := L.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (N.projection L hn.symm)
  have hP : AnalyticOnNhd ℂ (fun u => P (f u)) (Metric.ball 0 R) :=
    fun y hy => (P.analyticAt _).comp (hf hy)
  have he : (fun u => P (f u)) =ᶠ[𝓝 t] fun _ => 0 := by
    have hu : Tendsto (fun u : Vec d => u - t) (𝓝 t) (𝓝 0) := by
      simpa only [id_eq, sub_self] using (continuous_id.sub continuous_const : Continuous (fun u : Vec d => u-t)).tendsto t
    filter_upwards [hu.eventually hL] with y hy
    rw [add_sub_cancel] at hy
    exact (Submodule.projection_apply_eq_zero_iff hn.symm).mpr hy
  have hh := hP.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected ht he
  apply h L
  filter_upwards [Metric.ball_mem_nhds _ hR] with y hy
  exact (Submodule.projection_apply_eq_zero_iff hn.symm).mp (hh hy)

private theorem least_span (f : Vec d → T) :
    ∃ K : Submodule ℂ T, IsLeast {L | ∀ᶠ t in 𝓝 0, f t ∈ L} K := by
  classical
  have hex : ∃ n, ∃ K : Submodule ℂ T, (∀ᶠ t in 𝓝 0, f t ∈ K) ∧ Module.finrank ℂ K = n :=
    ⟨_, ⊤, Eventually.of_forall fun _ => Submodule.mem_top, rfl⟩
  obtain ⟨K, hK, hk⟩ := Nat.find_spec hex
  refine ⟨K, hK, fun L hL => ?_⟩
  have hh : Module.finrank ℂ K ≤ Module.finrank ℂ ↥(K ⊓ L) :=
    hk.trans_le (Nat.find_min' hex ⟨K ⊓ L, hK.and hL, rfl⟩)
  exact (Submodule.eq_of_le_of_finrank_le inf_le_left hh).symm.le.trans inf_le_right

structure WedgeBasis (K : Submodule ℂ T) (m : ℕ) where
  embed : Matrix I (Fin m) ℂ
  project : Matrix (Fin m) I ℂ
  mem : ∀ v, embed.mulVec v ∈ K
  retract : project * embed = 1
  section_eq : ∀ v ∈ K, embed.mulVec (project.mulVec v) = v

namespace WedgeBasis

theorem exists_basis (K : Submodule ℂ T) : Nonempty (WedgeBasis K (Module.finrank ℂ K)) := by
  let F := (Module.finBasis ℂ K).equivFun
  obtain ⟨N, hn⟩ := K.exists_isCompl
  let A := K.subtype.comp F.symm.toLinearMap
  let B := F.toLinearMap.comp (K.projectionOnto N hn)
  have hr (v : K) : B v.val = F v := by simp [B]
  refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B, ?_, ?_, ?_⟩
  · intro v
    rw [LinearMap.toMatrix'_mulVec]
    exact (F.symm v).property
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    exact (hr (F.symm v)).trans (F.apply_symm_apply _)
  intro v hv
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, hr ⟨v, hv⟩]
  exact congrArg Subtype.val (F.symm_apply_apply ⟨v, hv⟩)

variable {K : Submodule ℂ (Rows r k → ℂ)} (B : WedgeBasis K m)

def restrict (D : Matrix I I ℂ) : Mat m := B.project * D * B.embed

theorem lift_restrict {D : Matrix I I ℂ} (hD : MapsTo D.mulVec K K) :
    B.embed * B.restrict D = D * B.embed := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  simp only [restrict, ← mulVec_mulVec]
  exact B.section_eq _ (hD (B.mem v))

theorem restrict_zero {D : Matrix I I ℂ} (hD : MapsTo D.mulVec K K)
    (hz : B.restrict D = 0) : K ≤ D.mulVecLin.ker := by
  intro v hv
  change D.mulVec v = 0
  rw [← B.section_eq v hv, mulVec_mulVec, ← B.lift_restrict hD, hz, Matrix.mul_zero, zero_mulVec]

def vec (f : Vec d → T) (y : Vec d) : Vec m := B.project.mulVec (f y)

theorem spans {f : Vec d → T} (hK : IsLeast {L | ∀ᶠ t in 𝓝 0, f t ∈ L} K) :
    SpansGerm (B.vec f) := by
  intro L hL
  have hh : K ≤ L.comap B.project.mulVecLin := hK.2 hL
  apply top_unique
  intro v _
  have hv : B.project.mulVec (B.embed.mulVec v) ∈ L := hh (B.mem v)
  rwa [mulVec_mulVec, B.retract, one_mulVec] at hv


/-- The restricted semilinear comparison, without assuming that the
chosen basis of the span has algebraic coordinates. -/
theorem compares {σ : ArithmeticAut} {f g h : Vec d → T} (C : Matrix I I ℂ)
    (hk : ∀ᶠ t in 𝓝 0, f t ∈ K) (hs : SpansGerm (B.vec f))
    (hp : ∀ i, RayPair σ (fun t => g t i) (fun t => h t i))
    (he : ∀ᶠ t in 𝓝 0, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      g t = a • f t ∧ C.mulVec (h t) = b • f t) :
    ∃ M : Mat m, M.det ≠ 0 ∧ B.embed * M = C * B.embed.map σ ∧
      ∀ᶠ t in 𝓝 0, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
        B.vec g t = a • B.vec f t ∧ M.mulVec ((B.project.map σ).mulVec (h t)) = b • B.vec f t := by
  let L := C * B.embed.map σ
  let M := B.project * L
  let y := fun t => (B.project.map σ).mulVec (h t)
  have hg : ∀ᶠ t in 𝓝 0, B.embed.mulVec (B.project.mulVec (g t)) = g t := by
    filter_upwards [he, hk] with t ht hkt
    obtain ⟨a, _, _, _, ha, _⟩ := ht
    exact B.section_eq _ (ha.symm ▸ K.smul_mem a hkt)
  have hh : ∀ᶠ t in 𝓝 0, (B.embed.map σ).mulVec (y t) = h t := by
    simp only [funext_iff, eventually_all]
    intro i
    exact (RayPair.linear B.embed (RayPair.linear B.project hp) i).transfer (hp i)
      (hg.mono fun _ hu => congrFun hu i)
  have hy : ∀ᶠ t in 𝓝 0, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      B.vec g t = a • B.vec f t ∧ L.mulVec (y t) = b • f t ∧ M.mulVec (y t) = b • B.vec f t := by
    filter_upwards [he, hh] with t ht hht
    obtain ⟨a, b, ha, hb, hg, hh'⟩ := ht
    have hl : L.mulVec (y t) = b • f t := by
      unfold L
      rw [← mulVec_mulVec, hht, hh']
    refine ⟨a, b, ha, hb, by simp only [vec, hg, mulVec_smul], hl, ?_⟩
    simp only [M, ← mulVec_mulVec, hl, mulVec_smul, vec]
  have hm : M.mulVecLin.range = ⊤ := by
    apply hs
    filter_upwards [hy] with t ht
    obtain ⟨_, b, _, hb, _, _, hmt⟩ := ht
    exact (M.mulVecLin.range.smul_mem_iff hb).mp ⟨y t, hmt⟩
  obtain ⟨N, hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective M.mulVec from LinearMap.range_eq_top.mp hm)
  have hdet := det_ne_zero_of_right_inverse hN
  have hu := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)
  have hi : (L * M⁻¹ - B.embed).mulVecLin.ker = ⊤ := by
    apply hs
    filter_upwards [hy, hk] with t ht hkt
    obtain ⟨_, b, _, hb, _, hlt, hmt⟩ := ht
    apply ((L * M⁻¹ - B.embed).mulVecLin.ker.smul_mem_iff hb).mp
    change (L * M⁻¹ - B.embed).mulVec (b • B.vec f t) = 0
    rw [sub_mulVec, sub_eq_zero, mulVec_smul B.embed, ← hmt, mulVec_mulVec, Matrix.mul_assoc,
      hu, Matrix.mul_one, hlt, vec, B.section_eq _ hkt]
  have heq : L * M⁻¹ = B.embed := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    have hw : (L * M⁻¹ - B.embed).mulVec w = 0 :=
      show w ∈ (L * M⁻¹ - B.embed).mulVecLin.ker by rw [hi]; exact Submodule.mem_top
    rwa [sub_mulVec, sub_eq_zero] at hw
  refine ⟨M, hdet, ?_, ?_⟩
  · change B.embed * M = L
    rw [← heq, Matrix.mul_assoc, hu, Matrix.mul_one]
  filter_upwards [hy] with t ht
  obtain ⟨a, b, ha, hb, hg, _, hm⟩ := ht
  exact ⟨a, b, ha, hb, hg, hm⟩

theorem intertwines {σ : ArithmeticAut} {M : Mat m} {D E C : Matrix I I ℂ}
    (hm : B.embed * M = C * B.embed.map σ)
    (he : E * C = C * D.map σ) (hD : MapsTo D.mulVec K K) :
    B.restrict E * M = M * (B.restrict D).map σ := by
  have hj := congrArg (fun A : Matrix I (Fin m) ℂ => A.map σ) (B.lift_restrict hD)
  simp only [Matrix.map_mul] at hj
  change B.project * E * B.embed * M = _
  rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, Matrix.mul_assoc B.project E, he,
    ← Matrix.mul_assoc B.project, Matrix.mul_assoc, ← hj, ← Matrix.mul_assoc,
    Matrix.mul_assoc B.project, ← hm, ← Matrix.mul_assoc B.project, B.retract, one_mul]

end WedgeBasis

variable {p : PrimeChart.Pol d} {x : part p} {V : Variation (model p) r} {q : ℤ}
    {e : Rows r k} {F : Vec d → Mat r}

/-- Local coordinates can be chosen in the minimal monodromy-stable
span of this step. Only the flag of F is prescribed. -/
theorem exists_wedge_basis (he : Select V.label q e)
    (hf : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ step V.label (F t) q = step V.label (V.H x (shift x t)) q) :
    ∃ (K : Submodule ℂ T) (m : ℕ) (B : WedgeBasis K m),
      IsLeast {L | supports V e x x L} K ∧ (∀ᶠ t in 𝓝 0, wedge e (F t) ∈ K) ∧
        SpansGerm (B.vec (fun t => wedge e (F t))) := by
  have ht (L : Submodule ℂ T) : supports V e x x L ↔ ∀ᶠ t in 𝓝 0, wedge e (F t) ∈ L := by
    unfold supports
    rw [(model p).eventually_point_iff, near_iff_shift]
    apply eventually_congr
    filter_upwards [hf, (near_iff_shift x _).mp (V.openPatch x x (V.covers x))] with t h hp
    obtain ⟨a, ha, heq⟩ := he.proportional (V.polarized _ _ hp).basis h.1 h.2.subset
    rw [ProjectiveModel.value_point, heq, L.smul_mem_iff ha]
  obtain ⟨K, hK⟩ := least_span (fun t => wedge e (F t))
  obtain ⟨B⟩ := WedgeBasis.exists_basis K
  exact ⟨K, _, B, ⟨(ht K).mpr hK.1, fun L hl => hK.2 ((ht L).mp hl)⟩, hK.1, B.spans hK⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Choosing intrinsic measurements on a filtration step
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter Set HodgeMinors AffinePrincipal PlaneVariation
open scoped Topology
noncomputable section
variable {d r k : ℕ} {p : PrimeChart.Pol d} {x : part p}
  {V : Variation (model p) r} {q : ℤ} {F : Vec d → Mat r}

/-- Coordinates and a projective frame on the span of a marked
determinant line. The basis need not be defined over the algebraics. -/
structure StepFrame (V : Variation (model p) r) (x : part p) (F : Vec d → Mat r) (q : ℤ) where
  k : ℕ
  e : Rows r k
  select : Select V.label q e
  K : Submodule ℂ (Rows r k → ℂ)
  least : IsLeast {L | supports V e x x L} K
  member : ∀ᶠ t in 𝓝 0, wedge e (F t) ∈ K
  m : ℕ
  basis : WedgeBasis K m
  spans : SpansGerm (basis.vec (fun t => wedge e (F t)))
  recipe : Normalize.FrameData m
  valid : recipe.Valid (basis.vec (fun t => wedge e (F t)))

namespace StepFrame

variable (B : StepFrame V x F q)

def coordinates : Vec d → Vec B.m := B.basis.vec (fun t => wedge B.e (F t))

private theorem project_analytic {m : ℕ} {g : Vec d → Rows r k → ℂ} {y : Vec d}
    (P : Matrix (Fin m) (Rows r k) ℂ) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun t => P.mulVec (g t)) y :=
  ((LinearMap.toContinuousLinearMap P.mulVecLin).analyticAt _).comp hg

theorem analytic (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) :
    AnalyticAt ℂ B.coordinates 0 :=
  project_analytic B.basis.project (analytic_wedge_frame B.e ha)

theorem exists_gauge (q : ℤ) (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hf : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ ∀ l, step V.label (F t) l = step V.label (V.H x (shift x t)) l) :
    Nonempty (StepFrame V x F q) := by
  obtain ⟨k, e, he⟩ := exists_select V.label q
  obtain ⟨K, m, S, hl, hk, hs⟩ := exists_wedge_basis he (hf.mono fun _ h => ⟨h.1, h.2 q⟩)
  let f := S.vec (fun t => wedge e (F t))
  have hn : f 0 ≠ 0 := by
    have heq : S.embed.mulVec (f 0) = wedge e (F 0) := S.section_eq _ hk.self_of_nhds
    intro hz
    rw [hz, mulVec_zero] at heq
    exact he.wedge_ne hf.self_of_nhds.1 heq.symm
  have ht : AnalyticAt ℂ f 0 := project_analytic S.project (analytic_wedge_frame e ha)
  obtain ⟨R, hR⟩ := Normalize.FrameData.exists_valid ht hn hs
  exact ⟨k, e, he, K, hl, hk, m, S, hs, R, hR⟩

def matrix (A : Mat r) : Mat B.m := B.basis.restrict (action B.k A)

def localFrame (y : Vec d) : Mat B.m := B.recipe.field B.coordinates y

def measure (y : Vec d) : Mat r →ₗ[ℂ] Mat B.m where
  toFun A := (B.localFrame y)⁻¹ * B.matrix A * B.localFrame y
  map_add' A C := by simp only [matrix, WedgeBasis.restrict, action_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by simp [matrix, WedgeBasis.restrict, action_smul]

theorem analytic_measure (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (A : Mat r) (i j : Fin B.m) : AnalyticAt ℂ (fun t => B.measure t A i j) 0 :=
  B.valid.read_analytic (B.analytic ha) (B.matrix A) i j

theorem detects (hp : p ≠ 0) {A : Mat r} (hA : A ∈ lie (V.algebraicMonodromy x))
    (hz : B.measure 0 A = 0) : supports V B.e x x (action B.k A).mulVecLin.ker := by
  have hd : IsUnit (B.localFrame 0).det := isUnit_iff_ne_zero.mpr B.valid.2
  have hm : B.matrix A = 0 := by
    change (B.localFrame 0)⁻¹ * B.matrix A * B.localFrame 0 = 0 at hz
    have he := congrArg (fun D => B.localFrame 0 * D * (B.localFrame 0)⁻¹) hz
    simpa only [← mul_assoc, mul_nonsing_inv _ hd, one_mul, mul_zero, zero_mul,
      mul_nonsing_inv_cancel_right _ _ hd] using he
  letI : IrreducibleSpace (part p) := inferInstanceAs (IrreducibleSpace (obj p hp).X)
  have h := lie_preserves V (obj p hp).smooth B.select B.least hA
  exact B.least.1.mono fun _ ht => B.basis.restrict_zero h hm ht

end StepFrame

/-- All the steps share a single comparison of the marked germs. -/
structure StepComparison (a : Fin r → ℤ) (F G H : Vec d → Mat r) (σ : ArithmeticAut) (E : Mat r) : Prop where
  invertible : E.det ≠ 0
  jets : ∀ i j, RayPair σ (fun t => G t i j) (fun t => H t i j)
  flags : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ (G t).det ≠ 0 ∧ (H t).det ≠ 0 ∧
    ∀ q, step a (G t) q = step a (F t) q ∧ step a (E * H t) q = step a (G t) q

theorem StepComparison.proportional {a : Fin r → ℤ} {G H : Vec d → Mat r}
    {σ : ArithmeticAut} {E : Mat r} (h : StepComparison a F G H σ E) {e : Rows r k}
    (he : Select a q e) : ∀ᶠ t in 𝓝 0, ∃ b c : ℂ, b ≠ 0 ∧ c ≠ 0 ∧
      wedge e (G t) = b • wedge e (F t) ∧
      (Plucker.power k E).mulVec (wedge e (H t)) = c • wedge e (F t) := by
  filter_upwards [h.flags] with t ht
  obtain ⟨b, hb, hG⟩ := he.proportional ht.1 ht.2.1 (ht.2.2.2 q).1.subset
  have hEH : (E * H t).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h.invertible ht.2.2.1
  obtain ⟨c, hc, hH⟩ := he.proportional ht.1 hEH ((ht.2.2.2 q).2.trans (ht.2.2.2 q).1).subset
  exact ⟨b, c, hb, hc, hG, (wedge_mul e E _).symm.trans hH⟩

theorem StepFrame.pair (B : StepFrame V x F q) (hp : p ≠ 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) :
    ∀ᶠ t in 𝓝 0, ∀ (σ : ArithmeticAut) (E : Mat r) (G H : Vec d → Mat r),
      StepComparison V.label (fun s => F (t+s)) G H σ E →
      ∀ A D : Mat r, A ∈ lie (V.algebraicMonodromy x) → D * E = E * A.map σ →
        ∀ i j, Normalize.Pair σ.toRingEquiv (fun s => B.measure (t+s) A i j)
          (fun s => B.measure (t+s) D i j) := by
  letI : IrreducibleSpace (part p) := inferInstanceAs (IrreducibleSpace (obj p hp).X)
  have hf := B.analytic ha
  filter_upwards [hf.eventually_analyticAt, B.valid.nearby hf, B.spans.nearby hf,
    B.member.eventually_nhds] with t ha' hv hs hk σ E G H hh A D hA hE i j
  let f := fun s => wedge B.e (F (t+s))
  let g := fun s => wedge B.e (G s)
  let h := fun s => wedge B.e (H s)
  let C := Plucker.power B.k E
  have ht : Tendsto (fun s => t+s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (show Continuous (fun s : Vec d => t+s) from continuous_const.add continuous_id).tendsto 0
  have hl : ∀ᶠ s in 𝓝 0, f s ∈ B.K := ht.eventually hk
  have hj : ∀ a, RayPair σ (fun u => g u a) (fun u => h u a) := RayPair.minors hh.jets B.e
  obtain ⟨M, hm, he, hprop⟩ := B.basis.compares C hl hs hj (hh.proportional B.select)
  have heq : action B.k D * C = C * (action B.k A).map σ := by
    exact (action_intertwines hE).trans (congrArg (C * ·) (action_map σ.toRingEquiv A))
  have hK := lie_preserves V (obj p hp).smooth B.select B.least hA
  have hw : B.matrix D * M = M * (B.matrix A).map σ := B.basis.intertwines he heq hK
  let u := fun s => B.coordinates (t+s)
  let v := B.basis.vec g
  let w := fun s => (B.basis.project.map σ).mulVec (h s)
  have hpair : ∀ a, RayPair σ (fun s => v s a) (fun s => w s a) := RayPair.linear B.basis.project hj
  have hu : AnalyticAt ℂ u 0 := ha'.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have hn : u 0 ≠ 0 := by
    have h' : B.basis.embed.mulVec (u 0) = f 0 := B.basis.section_eq _ hl.self_of_nhds
    intro hz
    rw [hz, mulVec_zero] at h'
    exact B.select.wedge_ne hh.flags.self_of_nhds.1 h'.symm
  have hv' : B.recipe.Valid u := hv
  have hread := hv'.pair_read (σ := σ.toRingEquiv) hu
    (analyticAt_pi_iff.mpr fun a => (hpair a).left) (analyticAt_pi_iff.mpr fun a => (hpair a).right)
    hn hm (fun a => (hpair a).rays) hprop hw i j
  unfold u at hread
  rw [B.recipe.read_shift, B.recipe.read_shift] at hread
  exact hread

theorem Intertwines.adjoint {σ : ArithmeticAut} {J : Operation r} {E : Mat r}
    (h : Intertwines σ J J E) (v : Vec r) :
    J (E.mulVec (σ ∘ v)) * E = E * (J v).map σ := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  have ht := h v (σ.symm ∘ u)
  have he : σ ∘ (σ.symm ∘ u) = u := funext fun i => σ.apply_symm_apply (u i)
  rw [he] at ht
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← ht]
  congr 1
  ext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
    σ.apply_symm_apply]

end
end ZilberPink.Coordinates.FlagJets.Recenter
