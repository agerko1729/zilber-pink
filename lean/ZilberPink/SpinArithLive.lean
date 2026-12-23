import ZilberPink.SpinArithInner
import ZilberPink.SpinDriftStep

/-!
# Each rational ternary ideal is unramified at every transcendental parameter
-/

/-!
## Projecting the field variation of a holomorphic highest vector to an ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {L : Block D.s} {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3}

theorem section_rate (δ : ArithmeticDerivation) (u : Vec 3) :
    δ ∘ L.proj.sectionMap.mulVec u = L.proj.sectionMap.mulVec (δ ∘ u) := by
  have hr (j k) : δ (L.proj.sectionMap j k) = 0 := by
    obtain ⟨q,hq⟩ := rational_of_fixed (x:=L.proj.sectionMap j k)
      (fun σ => congrFun (congrFun (L.proj.rational_section σ) j) k)
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  ext j
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,δ.leibniz,hr,mul_zero,add_zero,smul_eq_mul]

theorem section_step (hf : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧ v t ∈ piece a (H t) 1) :
    ∀ᶠ t in 𝓝 (coord i), L.proj.sectionMap.mulVec (v t) ∈ step D.moving.variation.label (E.C.C i t)⁻¹ 1 := by
  filter_upwards [hf,E.site i] with t ht hu
  rw [hu.1.2.2]
  exact piece_le_step le_rfl (ht.1.2.2.maps_piece ht.1.1.basis (D.moving.variation.polarized _ _ hu.1.2.1).basis 1 ht.2)

theorem tangent (δ : ArithmeticDerivation) (ha : AnalyticAt ℂ v (coord i)) (hn : v (coord i) ≠ 0)
    (hs : Shape a) (hf : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧ v t ∈ piece a (H t) 1) :
    ∃ c : ℂ, (L.proj.l (E.raw δ i (coord i))).mulVec (v (coord i)) +
      (δ ∘ v (coord i) - δ (coord i) • deriv v (coord i)) = c • v (coord i) := by
  let T := L.proj.sectionMap.mulVecLin.toContinuousLinearMap
  have he := (E.sample δ i).self_of_nhds.step_velocity ((T.analyticAt _).comp ha) (E.section_step hf)
  have hd := (T.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).deriv
  have ht := (E.site i).self_of_nhds.1
  rw [ht.2.2,hd] at he
  have hk := hf.self_of_nhds
  have hm := hk.1.2.1.maps_step (D.moving.variation.polarized _ _ ht.2.1).basis hk.1.1.basis 1 he
  change L.proj.q.mulVec ((E.raw δ i _).mulVec (L.proj.sectionMap.mulVec _) +
    (δ ∘ L.proj.sectionMap.mulVec _ - _ • L.proj.sectionMap.mulVec _)) ∈ _ at hm
  rw [section_rate,mulVec_add,mulVec_sub,mulVec_smul] at hm
  simp only [mulVec_mulVec,L.proj.right_inv,one_mulVec,←Matrix.mul_assoc] at hm
  exact highest_multiple hk.1.1 hs hn hk.2 hm

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## No highest line of a moving ideal is invariant under a derivation moving the parameter
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {J} {L : Block D.s} {a : Fin 3 → ℤ} {H : ℂ → Mat 3}

theorem not_eigen (hj : IsAtom J) (hl : Supported D J L) (hd : δ (coord i) ≠ 0)
    (hb : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t)
    {u : Vec 3} (hn : u ≠ 0) (hu : u ∈ piece a (H (coord i)) 1) (c : ℂ) :
    (L.proj.l (E.raw δ i (coord i))).mulVec u + δ ∘ u ≠ c • u := by
  intro h
  let A := E.raw δ i (coord i)
  let s := L.proj.sectionMap
  have hA := (E.traceless J hl δ i).self_of_nhds
  have he : A.mulVec (s.mulVec u) + δ ∘ s.mulVec u = c • s.mulVec u := by
    change (E.raw δ i (coord i)).mulVec (L.proj.sectionMap.mulVec u) + δ ∘ L.proj.sectionMap.mulVec u = _
    rw [section_rate,mulVec_mulVec,hA.lift,←mulVec_mulVec,←mulVec_add,h,mulVec_smul]
  have hh := (E.site i).and hb
  let W := D.moving.variation
  have hf : ∀ᶠ t in 𝓝 (coord i), line P t ∈ W.patch i ∧ L.atFrame W i a (H t) t :=
    hh.mono fun _ ht => ⟨ht.1.1.2.1,ht.2⟩
  have hs : s.mulVec u ∈ step W.label (E.C.C i (coord i))⁻¹ 0 := by
    obtain ⟨ht,hp⟩ := hh.self_of_nhds
    rw [ht.1.2.2]
    exact piece_le_step (by omega) (hp.2.2.maps_piece hp.1.basis (W.polarized _ _ ht.1.2.1).basis 1 hu)
  have hv := (E.sample δ i).self_of_nhds.step_germ hd ⟨c,he⟩ hs
  apply hn
  refine block_fixed_step D J L hj hl.image hf ?_
  filter_upwards [hh,hv] with t ht hk
  rw [ht.1.1.2.2] at hk
  have hz := ht.2.2.1.maps_step (W.polarized _ _ ht.1.1.2.1).basis ht.2.1.basis 0 hk
  simpa only [s,mulVec_mulVec,L.proj.right_inv,one_mulVec] using hz

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Unramifiedness at transcendental parameters -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {J} {L : Block D.s}

theorem exists_derivation (hn : ¬ IsAlgebraic ℚ (coord i)) : ∃ δ : ArithmeticDerivation, δ (coord i) ≠ 0 := by
  by_contra! h
  exact hn (ArithmeticDerivation.detects h)

include E in
theorem live (hJ : IsAtom J) (hL : Supported D J L) (hx : ¬ IsAlgebraic ℚ (coord i)) :
    ∃ v, L.Live D.moving.variation i v (coord i) := by
  have he := hL.image
  have hk := hL.kills
  have hQ := hL.form i
  obtain ⟨a,H,hf⟩ := exists_local_frame D J L hJ he hk i hQ
  obtain ⟨j,hj⟩ := block_has_positive D J L hJ he hf
  have hu (k : Fin 3) : a k ≤ a j := by
    by_cases h : k = j
    · rw [h]
    exact (others_nonpositive hf.self_of_nhds.2.1 hj h).trans hj.le
  have hb : ∀ᶠ t in 𝓝 (coord i), PuncturedLine.HorizontalAt 0 a L.Q H t := by
    filter_upwards [hf.eventually_nhds,(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)]
      with t ht ht'
    exact horizontal_at ht' ht
  obtain ⟨v,ha,hn,hs⟩ := exists_analytic_column hb j
  have hp : ∀ᶠ t in 𝓝 (coord i), v t ∈ piece a (H t) (a j) := hs.mono fun _ h => highest_piece hu h
  have hm : ∀ᶠ t in 𝓝[≠] (coord i), ∀ c : ℂ, deriv v t ≠ c • v t := by
    refine moving_ray ha hn fun hc => hn (block_fixed_step D J L hJ he hf ?_)
    filter_upwards [hp,hc] with t ht ht'
    obtain ⟨c,he⟩ := ht'
    rw [he]
    exact piece_le_step hj.le (FiniteMonodromy.columns_smul ht c)
  have hc : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧
      v t ≠ 0 ∧ v t ∈ piece a (H t) (a j) := by
    filter_upwards [hf,ha.continuousAt.eventually_ne hn,hp] with t h₁ h₂ h₃
    exact ⟨h₁.2,h₂,h₃⟩
  have hshape : a j = 1 ∧ Shape a := by
    obtain ⟨t,ht,hpol,hv,hstep,hpiece⟩ := (hm.and (hb.filter_mono nhdsWithin_le_nhds |>.and
      ((ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and
        ((hs.eventually_nhds.filter_mono nhdsWithin_le_nhds).and
        (hc.filter_mono nhdsWithin_le_nhds))))).exists
    exact shape_of_moving_column hj hpol hv hpiece.2.1 hstep ht
  rw [hshape.1] at hc
  have hh := hc.self_of_nhds
  refine ⟨v,a,H,⟨hh.1.1,hshape.2,ha,hn,hh.2.2,?_,?_⟩,hc⟩
  · obtain ⟨δ,hd⟩ := exists_derivation hx
    obtain ⟨b,hb'⟩ := E.tangent δ ha hn hshape.2 (hc.mono fun _ h => ⟨h.1,h.2.2⟩)
    intro c hh'
    apply E.not_eigen hJ hL hd (hc.mono fun _ h => h.1) hn hh.2.2 (b + δ (coord i) * c)
    rw [hh',smul_smul,←add_sub_assoc] at hb'
    rw [add_smul,←hb',sub_add_cancel]
  exact hc.mono fun _ h => h.1.1.orthogonal _ _ _ _ h.2.2 h.2.2 (by omega)

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
