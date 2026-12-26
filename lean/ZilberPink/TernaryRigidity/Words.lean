import ZilberPink.PermutedSpinSystem
import ZilberPink.PowerTraceDense
import ZilberPink.TernaryRigidity.Convergence
import ZilberPink.TernaryRigidity.Holonomy
import ZilberPink.TernaryRigidity.Monodromy
import ZilberPink.TernaryRigidity.Window

/-!
# A common power for all ternary summands

Compare the twisted and ordinary powers on each block, sum their
traces and remove the power.
-/

/-!
## Recovering traces from wordwise tests on powers

Finitely many tests on the cyclic group of a single word give the powered
character there. The remaining ordinary trace then ranges over a finite
set, so convergence fixes it eventually
-/

namespace ZilberPink.RiemannCover
open Coordinates AffineLine Arithmetic Filter Set PathCover Trace Tannakian
open scoped Topology
noncomputable section

theorem eventual_constant_of_finite {X I : Type} [TopologicalSpace X] [T1Space X]
    {l : Filter I} {f : I → X} {a : X} (hc : Tendsto f l (𝓝 a))
    {s : Set X} (hs : s.Finite) (he : ∀ᶠ i in l, f i ∈ s) : ∀ᶠ i in l, f i = a := by
  have ho : (s \ {a})ᶜ ∈ 𝓝 a := ((hs.subset (show s \ {a} ⊆ s from fun _ h => h.1)).isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [he, hc.eventually ho] with i hi hn
  by_contra hh
  exact hn ⟨hi, hh⟩

private theorem recover_power {G I : Type} [Group G] {l : Filter I} {r m : ℕ}
    (ρ : I → G →* Square ℚ_[2] r) (τ : G →* Square ℚ_[2] r) (hm : 0 < m)
    (he : ∀ g, ∀ᶠ i in l, powerTrace m (ρ i) g = powerTrace m τ g)
    (g : G) (hc : Tendsto (fun i => matrixTrace (ρ i) g) l (𝓝 (matrixTrace τ g))) :
    ∀ᶠ i in l, matrixTrace (ρ i) g = matrixTrace τ g := by
  let C := Multiplicative ℤ
  let p := zpowersHom G g
  let q := p.comp (powMonoidHom m)
  obtain ⟨S, hS, hs⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG C)
  let H := {i | powerTrace m ((ρ i).comp p) = powerTrace m (τ.comp p)}
  have hH : ∀ᶠ i in l, i ∈ H := by
    have ht := (Energy.finite_tests hs (2*r^2)).eventually_all.mpr fun u _ => he (p u)
    filter_upwards [ht] with i hi
    funext u
    apply Energy.trace_eq_of_short ((ρ i).comp q) (τ.comp q) hS _ u
    intro w hw hl
    change (ρ i (p (w.prod ^ m))).trace = (τ (p (w.prod ^ m))).trace
    rw [map_pow p]
    exact hi _ ⟨w, hw, hl, rfl⟩
  let ψ := fun i : H => (ρ i.val).comp p
  have hf : (range fun i => powerTrace m (ψ i)).Finite :=
    (finite_singleton (powerTrace m (τ.comp p))).subset (by rintro _ ⟨i, rfl⟩; exact i.property)
  apply eventual_constant_of_finite hc (finite_values_of_power ψ hm (Submodule.fg_span hf) (Multiplicative.ofAdd 1))
  filter_upwards [hH] with i hi
  refine ⟨⟨i, hi⟩, ?_⟩
  change matrixTrace (ρ i) (g ^ (1 : ℤ)) = _
  rw [zpow_one]

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (b : punctured P)

theorem finite_of_eventual_powers {m : ℕ} (hm : 0 < m)
    (he : ∀ g : Loops b, ∀ᶠ σ in fixing b, character V b ((profiniteAction b σ (eta _ g))^m) =
      character V b ((eta _ g)^m)) :
    (traceOrbit (complexAction (mark b)) (matrixTrace (V.dyadicPi (mark b)))).Finite := by
  let A := (V.dyadicPi (mark b)).comp (planeEquiv (mark b)).symm.toMonoidHom
  let ρ := fun σ => (A.comp (profiniteAction b σ).toMonoidHom).comp (eta (Loops b))
  let τ := A.comp (eta (Loops b))
  have hk (g : Loops b) : ∀ᶠ σ in fixing b, powerTrace m (ρ σ) g = powerTrace m τ g := by
    filter_upwards [he g] with σ h
    change character V b (profiniteAction b σ (eta _ (g^m))) = character V b (eta _ (g^m))
    rwa [map_pow, map_pow]
  exact finite_of_eventual_words V (mark b) fun g =>
    recover_power ρ τ hm hk g ((continuous_character V b).continuousAt.tendsto.comp (tendsto_action_fixing b (eta _ g)))

end
end ZilberPink.RiemannCover

/-!
## A common power on rational ternary ideals

The ideals may permute. After taking a power in the level-four
kernel, their ordinary traces sum to the whole moving trace
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Arithmetic Trace HalfTurns Filter Set
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {b : punctured P} {V : Variation (model P) r}

theorem Blocks.trace_read {I : Type} [Fintype I] (K : Blocks V I) (U : Matrix (Fin r) (Fin r) ℚ_[2]) :
    U.trace = ∑ i, ((K.part i).read U).trace := by
  obtain ⟨ι⟩ := padic_complex_embedding 2
  apply ι.injective
  simp only [map_sum, AddMonoidHom.map_trace, Block.map_read, MTQuotient.l_apply]
  conv_lhs => rw [←mul_one (U.map ι),←K.total, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Matrix.mul_assoc, trace_mul_cycle]

variable {D : V.MonodromySplit (smooth P) (mark b)}
local notation "W" => D.moving.variation
local notation "π" => levelFour W b

private theorem recover_pow {I : Type} {l : Filter I} {f : I → ℚ_[2]} {x : ℚ_[2]}
    (hc : Tendsto f l (𝓝 x)) {n : ℕ} (hn : 0 < n) (he : ∀ᶠ i in l, (f i)^n = x^n) :
    ∀ᶠ i in l, f i = x := by
  apply eventual_constant_of_finite hc
    (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hn (x^n)))
  filter_upwards [he] with i hi
  simp [Polynomial.IsRoot, hi]

namespace Supported
variable {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s} (hB : Supported D J B) (hJ : IsAtom J)
  (M : ℕ) (hM : ∀ g : Completed b, levelFour D.moving.variation b (g^M) = 1)
local notation "u" => LocalAction.powered π (representation hB hJ) M hM

def WordConjugacy : Prop :=
  ∀ g : Loops b, ∀ᶠ σ in fixing b, ∃ (A : M3 ℚ_[2]) (t : ℚ_[2]), A.det ≠ 0 ∧
    (u (profiniteAction b σ (eta _ g))).val.val * A = t • (A * (u (eta _ g)).val.val)

def WordTraces : Prop :=
  ∀ g : Loops b, ∀ᶠ σ in fixing b,
    (u (profiniteAction b σ (eta _ g))).val.val.trace = (u (eta _ g)).val.val.trace

theorem traces_of_conjugacy (h : hB.WordConjugacy hJ M hM) : hB.WordTraces hJ M hM := by
  intro g
  have hc := LocalAction.powered_continuous π (hB.representation hJ) M hM (hB.continuous_representation hJ)
  have ht : Continuous (fun a => (u a).val.val.trace) :=
    (Units.continuous_val.comp hc.subtype_val).matrix_trace
  apply recover_pow (ht.continuousAt.tendsto.comp (tendsto_action_fixing b (eta _ g))) (show 0 < 3 by decide)
  filter_upwards [h g] with σ hσ
  obtain ⟨A, t, ha, hc⟩ := hσ
  exact cube_conj ha hc

theorem read_of_traces (h : hB.WordTraces hJ M hM) (g : Loops b) :
    ∀ᶠ σ in fixing b, (B.read (onLine W b ((profiniteAction b σ (eta _ g))^M))).trace =
      (B.read (onLine W b ((eta _ g)^M))).trace := by
  let f := fun a : Completed b => (B.read (onLine W b (a^M))).trace
  have he (a : Completed b) : (u a).val.val.trace^2 = (f a)^2 := by
    let A := B.read (onLine W b (a^M))
    have hd : A.det^2 = 1 := det_sq (hB.form_det hJ) (hB.completed_equations ⟨a^M, hM a⟩).2
    change (A.det • A).trace^2 = A.trace^2
    rw [trace_smul, smul_eq_mul, mul_pow, hd, one_mul]
  have hc : Continuous f := (B.continuous_read.comp ((continuous_onLine W b).comp (continuous_id.pow M))).matrix_trace
  apply recover_pow (hc.continuousAt.tendsto.comp (tendsto_action_fixing b (eta _ g))) (show 0 < 2 by decide)
  filter_upwards [h g] with σ ht
  exact (he _).symm.trans ((congrArg (· ^ 2) ht).trans (he _))

end Supported

variable {I : Type} [Fintype I] (K : Blocks D.moving.variation I)

theorem Blocks.finite_of_word_traces {M : ℕ} (hm : 0 < M) (hM : ∀ g, π (g^M) = 1)
    (H : ∀ i, ∃ J, ∃ (hJ : IsAtom J) (hB : Supported D J (K.part i)), hB.WordTraces hJ M hM) :
    (traceOrbit (complexAction (mark b)) (matrixTrace (V.dyadicPi (mark b)))).Finite := by
  apply (D.finite_dyadic_moving_iff (continuous_complexAction (mark b))).mp
  refine finite_of_eventual_powers W b hm fun g => ?_
  have hi (i : I) : ∀ᶠ σ in fixing b,
      ((K.part i).read (onLine W b ((profiniteAction b σ (eta _ g))^M))).trace =
      ((K.part i).read (onLine W b ((eta _ g)^M))).trace := by
    obtain ⟨J, hJ, hB, h⟩ := H i
    exact hB.read_of_traces hJ M hM h g
  filter_upwards [eventually_all.mpr hi] with σ ht
  change (onLine W b _).trace = (onLine W b _).trace
  rw [K.trace_read, K.trace_read]
  exact Finset.sum_congr rfl fun i _ => ht i

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## A terminal loop representing a common power
The completed function need not preserve multiplication. Its conjugation
law uses the restricted representation, including after every twist
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
noncomputable section

variable {P : Finset ℂ} {b : punctured P} {r : ℕ} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}
local notation "W" => D.moving.variation
local notation "π" => levelFour W b

private theorem rat_proj {s : ℕ} (Q : MTQuotient s 3) (U : RationalChange s) :
    ∃ R : M3 ℚ, castQ ℂ R = normalize (Q.l U.l) := by
  have he (σ : ℂ ≃+* ℂ) : (Q.l U.l).map σ = Q.l U.l := by
    have ha : U.l.map σ = U.l := by
      ext i j
      obtain ⟨q, hq⟩ := U.l_rat i j
      change σ (U.l i j) = U.l i j
      rw [←hq, map_ratCast]
    simp only [MTQuotient.l_apply, Matrix.map_mul, Q.rational_q, Q.rational_section, ha]
  have hr (i j : Fin 3) : ∃ q : ℚ, (q : ℂ) = Q.l U.l i j :=
    rational_of_fixed (fun σ => congrFun₂ (he σ) i j)
  choose R hR using hr
  let T : M3 ℚ := R
  have hc : castQ ℂ T = Q.l U.l := Matrix.ext hR
  refine ⟨T.det • T, ?_⟩
  change _ = (Q.l U.l).det • Q.l U.l
  rw [←hc, show (castQ ℂ T).det = (T.det : ℂ) from ((algebraMap ℚ ℂ).map_det T).symm]
  ext i j
  exact map_mul (algebraMap ℚ ℂ) _ _

namespace Supported
variable (hB : Supported D J B) (hJ : IsAtom J) (M : ℕ) (hM : ∀ g, levelFour D.moving.variation b (g^M) = 1)
abbrev powerSystem : Completed b → SO B.form :=
  LocalAction.powered (levelFour D.moving.variation b) (hB.representation hJ) M hM

theorem shiftMatrix (g : Loops b) (γ : Path b b) (hg : FundamentalGroup.fromPath (.mk γ) = g^M) :
    ∃ R : M3 ℚ, castQ ℚ_[2] R = (hB.powerSystem hJ M hM (eta (Loops b) g)).val.val ∧
      castQ ℂ R = normalize (B.proj.l (transB W γ).l) := by
  obtain ⟨R, hR⟩ := rat_proj B.proj (transB W γ)
  refine ⟨R, ?_, hR⟩
  obtain ⟨ι⟩ := padic_complex_embedding 2
  have he := hB.powered_eta hJ ι M hM g
  rw [←hg] at he
  change _ = normalize (B.proj.l (transB W γ).l) at he
  rw [←hR] at he
  ext i j
  apply ι.injective
  exact (map_ratCast ι _).trans (congrFun₂ he i j).symm

theorem twistedPower (g a : Completed b) (σ : baseAut b) :
    let f := LocalAction.twist (hB.powerSystem hJ M hM) σ
    f (g^M*a*(g^M)⁻¹) = f g * f a * (f g)⁻¹ := by
  dsimp only
  let σ' := profiniteAction b σ
  change hB.powerSystem hJ M hM (σ' (g^M*a*(g^M)⁻¹)) = _
  rw [map_mul, map_mul, map_inv, map_pow]
  exact LocalAction.powered_conj π (hB.representation hJ) M hM ⟨(σ' g)^M, hM _⟩ (σ' a)

end Supported
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Projective conjugacy for each ordinary word, after taking a common power
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {b : punctured P} {r : ℕ} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}
local notation "W" => D.moving.variation
local notation "π" => levelFour W b

namespace Blocks
variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι) {F : ℂ → Mat D.s}
  (C : Realization D.moving.variation F) (k : ι) (hB : Supported D J (K.part k)) (hJ : IsAtom J)
  (M : ℕ) (hm : 0 < M) (hM : ∀ g, levelFour D.moving.variation b (g^M) = 1)

theorem has_shift (g : Loops b) :
    Nonempty ((K.rayModel C k hB hJ M hm hM).Shift (eta _ g)) := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (g^M).toPath
  change FundamentalGroup.fromPath (.mk γ) = g^M at hγ
  obtain ⟨R, hR, hr⟩ := hB.shiftMatrix hJ M hM g γ hγ
  have hk : basedLoop γ = (eta _ g)^M := by rw [basedLoop, hγ, map_pow]
  have hs : (K.part k).proj.Respects (transB W γ).l := by
    apply (hB.preserves_levelFour (.fromPath (.mk γ)) _).1
    rw [hγ, map_pow]
    exact hM _
  refine ⟨⟨γ, R, hR, ?_, ?_⟩⟩
  · intro x hx p
    let U := (K.part k).proj.l (transB W γ).l
    have hd : U.det ≠ 0 := (K.part k).proj.l_det_ne hs (transB W γ).det_left_ne_zero
    obtain ⟨c, hc, he⟩ := K.carried_trans C k hx p γ hs
    refine ⟨c * U.det⁻¹, mul_ne_zero hc (inv_ne_zero hd), ?_⟩
    change (K.part k).carried W (p.trans γ) = (c * U.det⁻¹) • (castQ ℂ R).mulVec ((K.part k).carried W p)
    rw [hr, show normalize U = U.det • U from rfl, smul_mulVec, smul_smul, mul_assoc,
      inv_mul_cancel₀ hd, mul_one]
    exact he
  intro σ a
  rw [hk]
  exact hB.twistedPower hJ M hM (eta _ g) a σ

theorem wordConjugacy (hd : FlatForm.Adapted C (fun _ => 1))
    (hk : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))
    (k : ι) (hB : Supported D J (K.part k)) (hJ : IsAtom J)
    (M : ℕ) (hm : 0 < M) (hM : ∀ g, levelFour D.moving.variation b (g^M) = 1) :
    hB.WordConjugacy hJ M hM := by
  have ht := K.dense_regular C hd hk
  have hh : ∀ᶠ y in 𝓝 b, y ≠ b → y ∈ K.regular C :=
    eventually_nhdsWithin_iff.mp (ht b)
  obtain ⟨U, hU, ho, hb⟩ := mem_nhds_iff.mp hh
  have hi : Subtype.val '' U ∈ 𝓝 b.val :=
    ((isOpen_punctured P).isOpenMap_subtype_val _ ho).mem_nhds ⟨b, hb, rfl⟩
  have hv : ∀ᶠ t in 𝓝[≠] b.val, t ∈ Subtype.val '' U := nhdsWithin_le_nhds hi
  obtain ⟨_,⟨x, ha, rfl⟩, hn⟩ := (hv.and self_mem_nhdsWithin).exists
  have hx := hU ha (fun he => hn (congrArg Subtype.val he))
  haveI := pathConnected_punctured P
  let p := PathConnectedSpace.somePath x b
  obtain ⟨A, hA, hw⟩ := (K.covered C k hB hJ M hm hM).words (K.open_regular C) ht hx p
  intro g
  obtain ⟨s⟩ := K.has_shift C k hB hJ M hm hM g
  filter_upwards [hA, hw _ s] with σ hn he
  obtain ⟨c, hc⟩ := he
  exact ⟨A σ, c, hn, hc⟩

end Blocks
end
end ZilberPink.Fuchsian.SpinSquare.Permuted
