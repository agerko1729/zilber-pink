import ZilberPink.Recenter.Equations
import ZilberPink.FlagJets.Arithmetic

/-!
# Transport of the comparison to a new center
-/

/-!
## Recentring conjugate Hodge flags along punctured lines

For two curves, matching Taylor coefficients at zero give a
horizontal filtered comparison of the conjugated first equation
with the second equation. Existence continues to one. There a
single semilinear change of marking works in every adapted basis.
It also carries a specified flat bilinear operation whenever the
initial comparison does. No values of analytic solutions are
passed through the field automorphism.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian FilteredLine LineJet DiskFlow Matrix Filter PlaneVariation OrbitDescent.Jet
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {σ : ArithmeticAut} {A B : FilteredLine.Data r} {x : ℂ}
    {P Q : Finset ℂ} {a : Fin r → ℤ} {C D : Mat r} {F G : ℂ → Mat r}

private theorem upper_of_germ {L : Mat r} (U : Flow A x) (W : Flow B x) (h : Germ a A B x L) :
    ∀ᶠ t in 𝓝 x, upper a (connect U.U W.U L t) := by
  obtain ⟨S, T, h₀, he⟩ := h
  have hk := connected_germ U.equation W.equation (he.mono fun _ ht => ht.1)
  simp only [W.initial, U.initial, h₀, inv_one, one_mul, mul_one] at hk
  filter_upwards [he, hk] with t ht hu
  rw [← hu]
  exact ht.2.2.forward.1

private theorem central_of_germ {L : Mat r} (h : Germ a A B x L) :
    L.det ≠ 0 ∧ upper a L ∧ BracketMap L (bracket A x) (bracket B x) := by
  obtain ⟨U, W, rfl, he⟩ := h
  have hm := he.self_of_nhds.2.2
  refine ⟨?_, hm.forward⟩
  intro h
  have hi := congrArg Matrix.det hm.right
  simp [det_mul, h] at hi

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
  {M : ProjectiveModel X m} {M' : ProjectiveModel Y n}
  {V : Variation M r} {V' : Variation M' r} {f : ℂ → X} {g : ℂ → Y}
  {hf : Curve M P f} {hg : Curve M' Q g} {J K : Operation r}

namespace Generic

variable {σ : ℂ ≃+* ℂ} {y : ℂ}

private theorem jets_iff_upper (U : Flow A x) (W : Flow (genericAct A σ) y) (Z : Flow B y)
    (ho : ConjugateODE σ U.state W.state) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (hp : upper a C) (hg : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0)
    (hf : ∀ᶠ t in 𝓝 0, Encodes a (U.direct t * C) (F t))
    (hk : ∀ᶠ t in 𝓝 0, Encodes a (Z.direct t * D) (G t)) :
    (∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) ↔
      ∀ᶠ t in 𝓝 y, upper a (connect W.U Z.U (D * (C.map σ)⁻¹) t) := by
  let T := connect W.U Z.U (D * (C.map σ)⁻¹)
  let H := coordinates a W (C.map σ)
  have hC := map_det (σ := σ) hc
  have hl := encodes_coordinates W hC (upper_map hp)
  have he : F =ᶠ[𝓝 0] coordinates a U C := by
    filter_upwards [hf, encodes_coordinates U hc hp, U.direct_eq] with t ht hj hi
    exact ht.unique hj (mul_det hi.1 hc)
  have hv (i j k) : σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => H t i j) 0 := by
    have h : (fun t => F t i j) =ᶠ[𝓝 0] (fun t => coordinates a U C t i j) :=
      he.mono fun _ hh => congrArg (fun R : Mat r => R i j) hh
    rw [h.iteratedDeriv_eq k]
    exact (coordinates_pair (σ := σ) a U W hc i j).iterated ho k
  have ht : ∀ᶠ t in 𝓝 0, T (y+t) * (W.direct t * C.map σ) = Z.direct t * D := by
    filter_upwards [W.direct_eq] with t hh
    change (Z.direct t * (D * (C.map σ)⁻¹) * (W.direct t)⁻¹) * _ = _
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hh.1),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC), mul_one]
  constructor
  · intro h
    have hij (i j : Fin r) : ∀ᶠ t in 𝓝 0, G t i j = H t i j := by
      have hH := ((coordinates_pair (σ := σ) a U W hc i j).analytic ho).2
      have hz := DifferentialTests.germ_zero ((hg i j).sub hH) (fun k => by
        rw [iteratedDeriv_sub (hg i j).contDiffAt hH.contDiffAt, sub_eq_zero]
        exact (h i j k).symm.trans (hv i j k))
      exact hz.mono fun _ ht => sub_eq_zero.mp ht
    apply untranslate
    filter_upwards [ht, hk, hl, W.direct_eq, eventually_all.mpr fun i => eventually_all.mpr (hij i)]
      with t hm hn hh hw he
    have he' : G t = H t := Matrix.ext he
    have hd' := mul_det (mul_det hw.1 hC) hh.1
    have hu := upper_mul hn.2.2 (upper_inverse hd' hh.2.2)
    rw [he', ← hm, mul_assoc (T (y+t)), mul_assoc (T (y+t)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd'), mul_one] at hu
    exact hu
  intro h i j k
  have he' : (fun t => G t i j) =ᶠ[𝓝 0] (fun t => H t i j) := by
    filter_upwards [(translate y).eventually h, ht, hk, hl, Z.direct_eq] with t hu hm hn hh hz
    have hv' : Encodes a (Z.direct t * D) (H t) := by
      refine ⟨hh.1, hh.2.1, ?_⟩
      rw [← hm, mul_assoc (T (y+t))]
      exact upper_mul hu hh.2.2
    rw [hn.unique hv' (mul_det hz.1 hd)]
  rw [he'.iteratedDeriv_eq k, hv]

/-- At conjugate centers, comparison of all flag jets in adapted
bases is equivalent to a local horizontal filtered isomorphism of
the conjugated equation with the target equation. -/
theorem chart_germ (H : Global V hf) (H' : Global V' hg)
    (ha : H.Adapted) (hb : H'.Adapted) (he : V'.label = V.label)
    (hj : J.Flat V) (hk : K.Flat V') (hx : x ∉ P) (hy : y ∉ Q) (hq : σ x = y)
    (hu : Chart V (f x) (fun t => f (x+t)) C F)
    (hv : Chart V' (g y) (fun t => g (y+t)) D G)
    (ht : Intertwines σ J K (D * (C.map σ)⁻¹)) :
    (∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) ↔
      Germ V.label (genericAct (H.operationData J) σ) (H'.operationData K) y
        ((H'.C (g y) y * D) * ((H.C (f x) x * C).map σ)⁻¹) := by
  have hL := H.C_det ⟨hx, V.covers _⟩
  have hd := mul_det hL hu.basis
  have hd' := mul_det (H'.C_det ⟨hy, V'.covers _⟩) hv.basis
  have hA := regular_data H J hj
  have hW := hA.generic_acted σ
  have hy' := generic_not_mem_image σ hx hq
  obtain ⟨U⟩ := exists_flow hA hx
  obtain ⟨W⟩ := exists_flow hW hy'
  obtain ⟨Z⟩ := exists_flow (regular_data H' K hk) hy
  have hp := (adapted_iff H ha ⟨hx, V.covers _⟩ hu.basis).mp fun p => by simpa only [add_zero] using hu.at_zero p
  have hw := chart_encodes H' K hb hy Z hv
  rw [he] at hw
  rw [jets_iff_upper U W Z (U.generic_ode σ W hA hx hq)
    hd hd' hp hv.analytic (chart_encodes H J ha hx U hu) hw]
  refine ⟨fun hh => ?_, upper_of_germ W Z⟩
  have h₁ := (native_flat H J hj hx U).generic_acted σ W hA hx hq
  refine Flow.germ h₁ (native_flat H' K hk hy Z) (mul_det hd' (inv_det (map_det hd))) ?_ hh
  have hl := (acted_product H J σ hj hx hq).inv (map_det hL)
  have hr := (native_product H' K hk hy).self_of_nhds
  simpa only [map_mul_mat, Matrix.mul_inv_rev, mul_assoc] using (hr.mul (intertwines_iff.mp ht)).mul hl

/-- A comparison between two normalized flag germs at zero implies
a comparison at one. The two curves and sets of punctures may differ.
The concluding change of marking works for every adapted basis. -/
theorem continue_operation (σ : ℂ ≃+* ℂ) (hf : Curve M P f) (hg : Curve M' Q g)
    (h₀ : 0 ∉ P) (h₀' : 0 ∉ Q) (h₁ : 1 ∉ P) (h₁' : 1 ∉ Q)
    (he : V'.label = V.label) (hj : J.Flat V) (hk : K.Flat V')
    (hu : Chart V (f 0) f C F) (hv : Chart V' (g 0) g D G)
    (ht : Intertwines σ J K (D * (C.map σ)⁻¹))
    (h : ∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧
      ∀ B : Mat r, B.det ≠ 0 → (∀ p, step V.label B p = step V.label (V.H (f 1) (f 1)) p) →
        let B' := E * B.map σ
        B'.det ≠ 0 ∧ (∀ p, step V'.label B' p = step V'.label (V'.H (g 1) (g 1)) p) ∧
          ∀ {U W : ℂ → Mat r}, Chart V (f 1) (fun t => f (1+t)) B U →
            Chart V' (g 1) (fun t => g (1+t)) B' W →
            ∀ i j k, σ (iteratedDeriv k (fun t => U t i j) 0) = iteratedDeriv k (fun t => W t i j) 0 := by
  obtain ⟨H, ha, _⟩ := exists_bounded_frame V hf
  obtain ⟨H', hb, _⟩ := exists_bounded_frame V' hg
  have hq₀ : σ 0 = 0 := map_zero σ
  have hq₁ : σ 1 = 1 := map_one σ
  have hi := (chart_germ H H' ha hb he hj hk h₀ h₀' hq₀
    (hu.congr (.of_forall fun t => by simp only [zero_add]))
    (hv.congr (.of_forall fun t => by simp only [zero_add])) ht).mp h
  have hp₀ : 0 ∉ P.image σ ∪ Q := by simp only [Finset.mem_union, not_or]; exact ⟨generic_not_mem_image σ h₀ hq₀, h₀'⟩
  have hp₁ : 1 ∉ P.image σ ∪ Q := by simp only [Finset.mem_union, not_or]; exact ⟨generic_not_mem_image σ h₁ hq₁, h₁'⟩
  obtain ⟨A, hA⟩ := germ_exists_of_germ ((regular_data H J hj).generic_acted σ) (regular_data H' K hk) hp₀ hp₁ ⟨_, hi⟩
  obtain ⟨ha', hau, hab⟩ := central_of_germ hA
  let L := H.C (f 1) 1
  let T := H'.C (g 1) 1
  have hL : L.det ≠ 0 := H.C_det ⟨h₁, V.covers _⟩
  have hT : T.det ≠ 0 := H'.C_det ⟨h₁', V'.covers _⟩
  let E := T⁻¹ * (A * L.map σ)
  have hE : E.det ≠ 0 := mul_det (inv_det hT) (mul_det ha' (map_det hL))
  have hJ : Intertwines σ J K E := intertwines_iff.mpr
    (((native_product H' K hk h₁').self_of_nhds.inv hT).mul (hab.mul (acted_product H J σ hj h₁ hq₁)))
  refine ⟨E, hE, hJ, fun B hB hB' => ?_⟩
  let B' := E * B.map σ
  have hd : B'.det ≠ 0 := mul_det hE (map_det hB)
  have hw : T * B' = A * (L * B).map σ := by
    simp only [B', E, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hT), map_mul_mat]
  refine ⟨hd, (adapted_iff H' hb ⟨h₁', V'.covers _⟩ hd).mpr ?_, ?_⟩
  · rw [he, hw]
    exact upper_mul hau (upper_map ((adapted_iff H ha ⟨h₁, V.covers _⟩ hB).mp hB'))
  intro U W hU hW
  have hJ' : Intertwines σ J K (B' * (B.map σ)⁻¹) := by
    rw [show B' = E * B.map σ from rfl, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (map_det hB)), mul_one]
    exact hJ
  apply (chart_germ H H' ha hb he hj hk h₁ h₁' hq₁ hU hW hJ').mpr
  change Germ _ _ _ _ ((T * B') * ((L * B).map σ)⁻¹)
  rw [hw, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (map_det (mul_det hL hB))), mul_one]
  exact hA

end Generic

/-- In native markings the derivative test is equivalent to a local
horizontal isomorphism of the two filtered equations. -/
theorem chart_germ (H : Global V hf) (H' : Global V' hg)
    (ha : H.Adapted) (hb : H'.Adapted) (he : V'.label = V.label)
    (hj : J.Flat V) (hk : K.Flat V') (hx : x ∉ P) (hy : x ∉ Q) (hq : IsAlgebraic ℚ x)
    (hu : Chart V (f x) (fun t => f (x+t)) C F)
    (hv : Chart V' (g x) (fun t => g (x+t)) D G)
    (ht : Intertwines σ J K (D * (C.map σ)⁻¹)) :
    (∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) ↔
      Germ V.label (act (H.operationData J) σ) (H'.operationData K) x
        ((H'.C (g x) x * D) * ((H.C (f x) x * C).map σ)⁻¹) :=
  Generic.chart_germ (σ := σ.toRingEquiv) H H' ha hb he hj hk hx hy (σ.fix hq) hu hv ht

theorem continue_operation (σ : ArithmeticAut) (hf : Curve M P f) (hg : Curve M' Q g)
    (h₀ : 0 ∉ P) (h₀' : 0 ∉ Q) (h₁ : 1 ∉ P) (h₁' : 1 ∉ Q)
    (he : V'.label = V.label) (hj : J.Flat V) (hk : K.Flat V')
    (hu : Chart V (f 0) f C F) (hv : Chart V' (g 0) g D G)
    (ht : Intertwines σ J K (D * (C.map σ)⁻¹))
    (h : ∀ i j k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧
      ∀ B : Mat r, B.det ≠ 0 → (∀ p, step V.label B p = step V.label (V.H (f 1) (f 1)) p) →
        let B' := E * B.map σ
        B'.det ≠ 0 ∧ (∀ p, step V'.label B' p = step V'.label (V'.H (g 1) (g 1)) p) ∧
          ∀ {U W : ℂ → Mat r}, Chart V (f 1) (fun t => f (1+t)) B U →
            Chart V' (g 1) (fun t => g (1+t)) B' W →
            ∀ i j k, σ (iteratedDeriv k (fun t => U t i j) 0) = iteratedDeriv k (fun t => W t i j) 0 :=
  Generic.continue_operation σ.toRingEquiv hf hg h₀ h₀' h₁ h₁' he hj hk hu hv ht h

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Global comparison of Taylor coefficients after a change of center

Two variations can live on different complex principal opens. Only
differences of coordinates between endpoints need to be conjugate.
The semilinear matrix at the new point works in every adapted basis.
There is no assertion that it preserves the integral lattice.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Filter PlaneVariation Fuchsian
open scoped Topology
noncomputable section

variable {d r b N : ℕ} {p q : PrimeChart.Pol d} {V : Variation (model p) r} {W : Variation (model q) r}
    {x y : part p} {z w : part q} {C D : Mat r} {F G : Vec d → Mat r}

private theorem onLines_le (h : Normalized V x C F) (hb : p.totalDegree ≤ b) :
    OnLines V.label b F := by
  refine ⟨h.analytic, fun v => ?_⟩
  obtain ⟨P, hz, hp, hf⟩ := shift_curve x v
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℂ => t • v) from continuous_id.smul continuous_const).tendsto 0
  exact inChart_of_curve V hf hz (hp.trans hb) (x := x) (by simpa using V.covers x) h.basis
    (by simp [h.zero]) (ht.eventually h.flags)

namespace Generic

/-- Corresponding jets in every adapted basis. The automorphism
need only fix the parameters specified in each application. -/
def Matches (V : Variation (model p) r) (x : part p) (W : Variation (model q) r) (z : part q)
    (σ : ℂ ≃+* ℂ) (E : Mat r) : Prop :=
  ∀ (B : Mat r) (U : Vec d → Mat r), Normalized V x B U →
    ∃ T, Normalized W z (E * B.map σ) T ∧
      ∀ v i j k, σ (rayJet U v i j k) = rayJet T (σ ∘ v) i j k

/-- Compare at x, z first. Only the relative displacements are required
to match. Flat bilinear operations can be carried along as well. -/
theorem move (σ : ℂ ≃+* ℂ) (hl : W.label = V.label)
    (hf : Normalized V x C F) (hg : Normalized W z D G)
    (hj : ∀ v i j k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k)
    {J K : Operation r} (ha : J.Flat V) (hb : K.Flat W)
    (h₀ : Intertwines σ J K (D * (C.map σ)⁻¹))
    (hw : difference z w = σ ∘ difference x y) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧ Matches V y W w σ E := by
  let b := max p.totalDegree q.totalDegree
  obtain ⟨N, _, hN⟩ := exists_order V.label b
  let f := joinPoints x y N
  let g := joinPoints z w N
  have hu : Chart V (f 0) f C (F ∘ path N 1 (difference x y)) := by
    rw [show f 0 = x from joinPoints_zero ..]
    exact start_chart x y N hf
  have hv : Chart W (g 0) g D (G ∘ path N 1 (difference z w)) := by
    rw [show g 0 = z from joinPoints_zero ..]
    exact start_chart z w N hg
  have h := continue_operation σ (curve x y N) (curve z w N)
    (zero_ordinary x y N) (zero_ordinary z w N) (one_ordinary x y N) (one_ordinary z w N) hl ha hb hu hv h₀
    (fun i j k => by
      rw [hw]
      exact start_jet (σ := σ) N i j (hf.analytic i j) (hg.analytic i j)
        (fun v l => hj v i j l) _ k)
  simp only [joinPoints_one] at h
  obtain ⟨E, hE, he, hs⟩ := h
  refine ⟨E, hE, he, fun B U hU => ?_⟩
  have hinit := hU.flags.self_of_nhds.2.2
  rw [hU.zero, mul_one, shift_zero] at hinit
  obtain ⟨hd, ht, hc⟩ := hs B hU.basis hinit
  obtain ⟨T, hT⟩ := exists_normalized W w hd ht
  have hm := hc (end_chart x y N hU) (end_chart z w N hT)
  have hB : OnLines V.label b T := hl ▸ onLines_le hT (le_max_right ..)
  refine ⟨T, hT, fun v i j k => hN.map_of_arc (onLines_le hU (le_max_left ..)) hB
    σ.toRingHom i j ?_ v k⟩
  intro a hA
  rw [← end_jet x y N hU i j hA, ← end_jet z w N hT i j hA]
  exact hm i j a

/-- One finite sample at the original pair of centers suffices for
all endpoint and jet comparisons, in arbitrary rank. -/
theorem move_of_arc (σ : ℂ ≃+* ℂ) (hl : W.label = V.label)
    (hN : Determines V.label (max p.totalDegree q.totalDegree) N)
    (hf : Normalized V x C F) (hg : Normalized W z D G)
    (hj : ∀ i j k, k ≤ length d N → σ (arcJet N F i j k) = arcJet N G i j k)
    {J K : Operation r} (ha : J.Flat V) (hb : K.Flat W)
    (h₀ : Intertwines σ J K (D * (C.map σ)⁻¹)) (hw : difference z w = σ ∘ difference x y) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧ Matches V y W w σ E := by
  apply move σ hl hf hg _ ha hb h₀ hw
  have hB := onLines_le hg (le_max_right p.totalDegree q.totalDegree)
  rw [hl] at hB
  exact fun v i j k => hN.map_of_arc (onLines_le hf (le_max_left ..)) hB
    σ.toRingHom i j (hj i j) v k
end Generic

/-- A comparison of directional Taylor jets in every adapted basis. -/
def Matches (V : Variation (model p) r) (x : part p) (W : Variation (model q) r) (z : part q)
    (σ : ArithmeticAut) (E : Mat r) : Prop :=
  ∀ (B : Mat r) (U : Vec d → Mat r), Normalized V x B U →
    ∃ T, Normalized W z (E * B.map σ) T ∧
      ∀ v i j k, σ (rayJet U v i j k) = rayJet T (σ ∘ v) i j k

theorem move (σ : ArithmeticAut) (hl : W.label = V.label)
    (hf : Normalized V x C F) (hg : Normalized W z D G)
    (hj : ∀ v i j k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k)
    {J K : Operation r} (ha : J.Flat V) (hb : K.Flat W)
    (h₀ : Intertwines σ J K (D * (C.map σ)⁻¹))
    (hw : difference z w = σ ∘ difference x y) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧ Matches V y W w σ E :=
  Generic.move σ.toRingEquiv hl hf hg hj ha hb h₀ hw

theorem move_of_arc (σ : ArithmeticAut) (hl : W.label = V.label)
    (hN : Determines V.label (max p.totalDegree q.totalDegree) N)
    (hf : Normalized V x C F) (hg : Normalized W z D G)
    (hj : ∀ i j k, k ≤ length d N → σ (arcJet N F i j k) = arcJet N G i j k)
    {J K : Operation r} (ha : J.Flat V) (hb : K.Flat W)
    (h₀ : Intertwines σ J K (D * (C.map σ)⁻¹)) (hw : difference z w = σ ∘ difference x y) :
    ∃ E : Mat r, E.det ≠ 0 ∧ Intertwines σ J K E ∧ Matches V y W w σ E :=
  Generic.move_of_arc σ.toRingEquiv hl hN hf hg hj ha hb h₀ hw

/-- Every pair of arithmetically conjugate points admits a comparison.
The definition does not demand a rational map on the flat lattice. -/
def Compares (V : Variation (model p) r) : Prop :=
  ∀ (σ : ArithmeticAut) (y w : part p), (back p w).val = σ ∘ (back p y).val →
    ∃ E, E.det ≠ 0 ∧ Matches V y V w σ E

/-- Joint comparison with a prescribed flat bilinear operation. -/
def ComparesWith (V : Variation (model p) r) (J : Operation r) : Prop :=
  ∀ (σ : ArithmeticAut) (y w : part p), (back p w).val = σ ∘ (back p y).val →
    ∃ E, E.det ≠ 0 ∧ Intertwines σ J J E ∧ Matches V y V w σ E

def AlgebraicJets (F : Vec d → Mat r) : Prop :=
  ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ i j k, IsAlgebraic ℚ (rayJet F v i j k)

theorem comparesWith_of_jets (hf : Normalized V x C F) (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
    (ha : AlgebraicJets F) {J : Operation r} (hJ : J.Flat V)
    (ht : ∀ σ, Intertwines σ J J (C * (C.map σ)⁻¹)) : ComparesWith V J := by
  intro σ y w hw
  have hd : difference x w = σ ∘ difference x y := by
    ext i
    simp only [difference, hw, Function.comp_apply, Pi.sub_apply, map_sub, σ.fix (hx i)]
  have hm (v : Vec d) (i j : Fin r) (k : ℕ) : σ (rayJet F v i j k) = rayJet F (σ ∘ v) i j k := by
    apply rays_of_field (σ := σ.toRingEquiv) (algebraicClosure ℚ ℂ)
      (fun a h => σ.fix (mem_algebraicClosure_iff.mp h)) (hf.analytic i j) _ v k
    exact fun u hu l => mem_algebraicClosure_iff.mpr (ha u (fun t => mem_algebraicClosure_iff.mp (hu t)) i j l)
  exact move σ rfl hf hf hm hJ hJ (ht σ) hd

theorem compares_of_jets (hf : Normalized V x C F) (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i))
    (ha : AlgebraicJets F) : Compares V := by
  have hj : (0 : Operation r).Flat V := by simp [Operation.Flat, Operation.Invariant]
  have ht (σ : ArithmeticAut) : Intertwines σ (0 : Operation r) 0 (C * (C.map σ)⁻¹) := by
    intro a b
    have hz : σ ∘ (0 : Vec r) = 0 := by ext; simp
    simp [hz]
  intro σ y w hw
  obtain ⟨E, hE, _, he⟩ := comparesWith_of_jets hf hx ha hj ht σ y w hw
  exact ⟨E, hE, he⟩

private theorem exists_algebraic_center (hp : p ≠ 0) :
    ∃ x : part p, ∀ i, IsAlgebraic ℚ ((back p x).val i) := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℂ)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro u hu
  rw [map_zero]
  by_contra hn
  obtain ⟨i, hi⟩ := h (into p ⟨u, hn⟩)
  rw [back_into] at hi
  obtain ⟨a, ha⟩ := hu i (Set.mem_univ _)
  apply hi
  change IsAlgebraic ℚ (u i)
  rw [← ha]
  exact mem_algebraicClosure_iff.mp (intCast_mem (algebraicClosure ℚ ℂ) a)

/-- Arithmetic comparison of flag jets holds globally in ranks at
most three on a principal open over the algebraic numbers. -/
theorem compares_small (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (V : Variation (model p) r) (hr : r ≤ 3) : Compares V := by
  obtain ⟨x, hx⟩ := exists_algebraic_center hp
  obtain ⟨C, F, hf, he⟩ := algebraic_jets_of_rank_le_three V x hr ha hx
  exact compares_of_jets hf hx he

/-- At an algebraic center with algebraic punctures, full Lie
monodromy and an arithmetic logarithmic connection on the selected
arc suffice for global jet comparison. -/
theorem compares_of_full (R B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ B →
      ∀ (x : (obj p hp).X), (∀ i, IsAlgebraic ℚ ((back p x).val i)) →
      (∀ t ∈ punctures x N, IsAlgebraic ℚ t) →
      ∀ (r : ℕ), r ≤ R → ∀ V : Variation (obj p hp).M r, V.FullMonodromyLie (obj p hp).smooth x →
      V.monodromyDimension x ≤ 5 ∨ ArithmeticConnection (V.pullback (regular_arcMap x N)) →
      Compares V := by
  obtain ⟨N, hN, h⟩ := algebraic_jets_of_full R B
  refine ⟨N, hN, fun d p hp hb x hx ht r hr V hf ha => ?_⟩
  obtain ⟨C, F, hc, he⟩ := h d p hp hb x ht r hr V hf ha
  exact compares_of_jets hc hx he

end
end ZilberPink.Coordinates.FlagJets.Recenter
