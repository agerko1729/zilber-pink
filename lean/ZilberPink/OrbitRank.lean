import ZilberPink.PointGroup
import ZilberPink.Filtered
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Arc tangents and the filtered orbit dimension

The arc tangents at the identity of a rational group form a complex
vector space. The flag stabilizer is a complex subspace too. The
independent-direction test is exactly the dimension of the induced
quotient, as used in the filtered-space arguments of §§8–9.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {r : ℕ} {S : Set (Mat r)}

/-- Products of arcs add their derivatives at the identity. -/
theorem RationalGroup.add_mem_lie (hS : RationalGroup S) {x y : Mat r}
    (hx : x ∈ lie S) (hy : y ∈ lie S) : x + y ∈ lie S := by
  obtain ⟨f, hf0, hfm, hf⟩ := hx
  obtain ⟨g, hg0, hgm, hg⟩ := hy
  refine ⟨fun t => f t * g t, by simp [hf0, hg0], ?_, ?_⟩
  · exact (hfm.and hgm).mono fun _ h => hS.mul_mem _ h.1 _ h.2
  intro i j
  have ha (k : Fin r) := ((hf i k).1).fun_mul (hg k j).1
  constructor
  · simp_rw [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => ha k
  · have h : deriv (fun t => (f t * g t) i j) 0 = (x * g 0 + f 0 * y) i j := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      rw [deriv_fun_sum (fun k _ => (ha k).differentiableAt)]
      apply Finset.sum_congr rfl
      intro k _
      rw [deriv_fun_mul (hf i k).1.differentiableAt (hg k j).1.differentiableAt,
        (hf i k).2, (hg k j).2]
    simpa only [hf0, hg0, mul_one, one_mul] using h

/-- Reparametrization of a complex arc scales its derivative. -/
theorem smul_mem_lie (c : ℂ) {x : Mat r} (hx : x ∈ lie S) : c • x ∈ lie S := by
  obtain ⟨f, hf0, hfm, hf⟩ := hx
  let u := fun t : ℂ => c * t
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.mul analyticAt_id
  have hu0 : u 0 = 0 := mul_zero _
  have hd : HasDerivAt u c 0 := by simpa [u] using (hasDerivAt_id (0 : ℂ)).const_mul c
  have ht : Tendsto u (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [hu0] using hu.continuousAt.tendsto
  refine ⟨f ∘ u, by simp only [Function.comp_apply, hu0, hf0], ht.eventually hfm, ?_⟩
  intro i j
  have ha : AnalyticAt ℂ (fun t => f t i j) (u 0) := hu0.symm ▸ (hf i j).1
  refine ⟨ha.comp hu, ?_⟩
  have hh := ((hf i j).1.differentiableAt.hasDerivAt.comp_of_eq 0 hd hu0.symm).deriv
  rw [(hf i j).2, mul_comm] at hh
  exact hh

/-- Complex space of arc tangents at the identity. -/
def lieSpace (hS : RationalGroup S) : Submodule ℂ (Mat r) where
  carrier := lie S
  zero_mem' := ⟨fun _ => 1, rfl, Eventually.of_forall fun _ => hS.one_mem,
    fun _ _ => ⟨analyticAt_const, by simp⟩⟩
  add_mem' := hS.add_mem_lie
  smul_mem' c _ h := smul_mem_lie c h

/-- A step of the flag viewed as a subspace. -/
def stepSpace (a : Fin r → ℤ) (B : Mat r) (p : ℤ) : Submodule ℂ (Vec r) where
  carrier := step a B p
  zero_mem' := ⟨0, by simp, Matrix.mulVec_zero B⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, fun i h => by simp [hu i h, hv i h], Matrix.mulVec_add ..⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    exact ⟨c • u, fun i h => by simp [hu i h], Matrix.mulVec_smul ..⟩

/-- The linear endomorphisms preserving every step of the flag. -/
def parabolicSpace (a : Fin r → ℤ) (B : Mat r) : Submodule ℂ (Mat r) where
  carrier := parabolic a B
  zero_mem' := by
    intro p v _
    rw [Matrix.zero_mulVec]
    exact (stepSpace a B p).zero_mem
  add_mem' := by
    intro x y hx hy p v hv
    rw [Matrix.add_mulVec]
    exact (stepSpace a B p).add_mem (hx p v hv) (hy p v hv)
  smul_mem' := by
    intro c x hx p v hv
    rw [Matrix.smul_mulVec]
    exact (stepSpace a B p).smul_mem c (hx p v hv)

variable (U P : Submodule ℂ (Mat r))

/-- Independence modulo the ambient subspace is independence in the
quotient by its restriction to the subspace of eligible directions. -/
theorem independentMod_iff_quotient (k : ℕ) :
    independentMod k (U : Set (Mat r)) (P : Set (Mat r)) ↔
      ∃ v : Fin k → (↥U ⧸ P.comap U.subtype), LinearIndependent ℂ v := by
  let Q := P.comap U.subtype
  have hsum (v : Fin k → U) (c : Vec k) :
      (∑ i, c i • (v i : Mat r)) ∈ P ↔ ∑ i, c i • Q.mkQ (v i) = 0 := by
    have h : (∑ i, c i • v i) ∈ Q ↔ Q.mkQ (∑ i, c i • v i) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change U.subtype (∑ i, c i • v i) ∈ P ↔ _ at h
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using h
  constructor
  · rintro ⟨T, hT, hi⟩
    let v : Fin k → U := fun i => ⟨T i, hT i⟩
    refine ⟨fun i => Q.mkQ (v i), Fintype.linearIndependent_iff.mpr ?_⟩
    intro c hc i
    exact congrFun (hi c ((hsum v c).2 hc)) i
  · rintro ⟨w, hw⟩
    choose v hv using fun i => Q.mkQ_surjective (w i)
    refine ⟨fun i => v i, fun i => (v i).property, ?_⟩
    intro c hc
    have h := (hsum v c).1 hc
    simp only [hv] at h
    exact funext (Fintype.linearIndependent_iff.mp hw c h)

/-- Computing the largest successful test with the ambient cutoff
`r²` gives exactly the filtered rank. -/
theorem maxRank_eq_filtered :
    (maxRank r (fun k => independentMod k (U : Set (Mat r)) (P : Set (Mat r))) : ℤ) =
      Filtered.rank P U := by
  classical
  let Q := P.comap U.subtype
  let n := finrank ℂ (↥U ⧸ Q)
  have hn : n ≤ r * r := by
    calc
      _ ≤ finrank ℂ U := Q.finrank_quotient_le
      _ ≤ finrank ℂ (Mat r) := U.finrank_le
      _ = _ := by simp [Mat, Module.finrank_matrix]
  let test := fun k => independentMod k (U : Set (Mat r)) (P : Set (Mat r))
  have ht : test n := by
    apply (independentMod_iff_quotient U P n).2
    exact ⟨finBasis ℂ (↥U ⧸ Q), (finBasis ℂ (↥U ⧸ Q)).linearIndependent⟩
  have he : maxRank r test = n := by
    apply le_antisymm _ (Nat.le_findGreatest hn ht)
    obtain ⟨v, hv⟩ := (independentMod_iff_quotient U P _).1 (Nat.findGreatest_spec hn ht)
    simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank
  rw [Filtered.rank_eq_quotient]
  exact congrArg (fun x : ℕ => (x : ℤ)) he

theorem orbitRank_eq_filtered (hS : RationalGroup S) (a : Fin r → ℤ) (B : Mat r) :
    (maxRank r (fun k => independentMod k (lie S) (parabolic a B)) : ℤ) =
      Filtered.rank (parabolicSpace a B) (lieSpace hS) :=
  maxRank_eq_filtered (lieSpace hS) (parabolicSpace a B)

theorem groupRank_eq_finrank (hS : RationalGroup S) :
    maxRank r (fun k => independentMod k (lie S) {0}) = finrank ℂ (lieSpace hS) := by
  have h := maxRank_eq_filtered (lieSpace hS) ⊥
  rw [Filtered.rank, inf_bot_eq, finrank_bot, Nat.cast_zero, sub_zero] at h
  exact Int.ofNat_inj.mp h

private theorem maxRank_exists {X : Type*} (Z : Set X) (hne : Z.Nonempty) (T : X → ℕ → Prop) :
    ∃ x ∈ Z, maxRank r (T x) = maxRank r (fun k => ∃ x ∈ Z, T x k) := by
  classical
  let test := fun k => ∃ x ∈ Z, T x k
  have hle (x : X) (hx : x ∈ Z) : maxRank r (T x) ≤ maxRank r test :=
    maxRank_mono fun _ h => ⟨x, hx, h⟩
  by_cases h : maxRank r test = 0
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, le_antisymm (hle x hx) (h.symm ▸ Nat.zero_le _)⟩
  · obtain ⟨x, hx, hh⟩ := Nat.findGreatest_of_ne_zero (P := test) (n := r * r) rfl h
    exact ⟨x, hx, le_antisymm (hle x hx) (Nat.le_findGreatest (Nat.findGreatest_le _) hh)⟩

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r)

/-- The complex space of arc tangents at the identity of the point group. -/
def pointLieSpace (x : X) : Submodule ℂ (Mat r) :=
  lieSpace (rational_pointGroup V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis)

/-- Filtered rank of the point group acting on the flag. -/
noncomputable def pointOrbitRank (x : X) : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H x x)) (V.pointLieSpace x)

variable [IrreducibleSpace X]

/-- The coordinate domain dimension is the largest filtered rank on the
subvariety. This statement alone does not locate a very general point. -/
theorem domain_isGreatest (Z : Subvariety X) :
    IsGreatest (V.pointOrbitRank '' (Z : Set X)) (V.data.a Z) := by
  let T := fun x k => independentMod k (lie (pointGroup V.weight V.label (V.H x x)))
    (parabolic V.label (V.H x x))
  have hr (x : X) : V.pointOrbitRank x = (maxRank r (T x) : ℤ) :=
    (orbitRank_eq_filtered (rational_pointGroup _ _ _ (V.polarized x x (V.covers x)).basis)
      V.label (V.H x x)).symm
  obtain ⟨x, hx, he⟩ := maxRank_exists (r := r) (Z : Set X) Z.isIrreducible.1 T
  constructor
  · refine ⟨x, hx, ?_⟩
    rw [hr, he]
    rfl
  · rintro _ ⟨y, hy, rfl⟩
    rw [hr]
    exact Int.ofNat_le.mpr (maxRank_mono (fun _ h => ⟨y, hy, h⟩))

/-- The coordinate group label is the largest dimension of the tangent
space of a point group on the subvariety. -/
theorem group_isGreatest (Z : Subvariety X) :
    IsGreatest ((fun x => finrank ℂ (V.pointLieSpace x)) '' (Z : Set X)) (V.data.g Z) := by
  let T := fun x k => independentMod k (lie (pointGroup V.weight V.label (V.H x x))) {0}
  have hr (x : X) : finrank ℂ (V.pointLieSpace x) = maxRank r (T x) :=
    (groupRank_eq_finrank
      (rational_pointGroup V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis)).symm
  obtain ⟨x, hx, he⟩ := maxRank_exists (r := r) (Z : Set X) Z.isIrreducible.1 T
  constructor
  · exact ⟨x, hx, (hr x).trans he⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hr y).le.trans (maxRank_mono (fun _ h => ⟨y, hy, h⟩))

end Variation
end ZilberPink.Coordinates
