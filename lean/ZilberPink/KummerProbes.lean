import ZilberPink.KummerFormula
import ZilberPink.FineAuxiliary
import ZilberPink.KummerReturns
import ZilberPink.KummerAbove
import ZilberPink.LineApproxLift

/-!
# Simultaneous packets in an interior arithmetic comparison

The exponent and the auxiliary points are common
to all the indicated polynomial degree bounds
and marking discrepancy tests.
-/

/-!
## Simultaneous packets above a one-dimensional inverse sheet

Subpower factors are absorbed by decreasing the
saving exponent. The degree in the packet bound
is the total degree over the projected coordinate.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Coordinates Filter Metric
open scoped Topology

variable {m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec m}

theorem simultaneous_projection (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hd : m = 1) (i : Fin m) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a i‖ ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (t : Vec m) (d h : ℕ),
      t ∈ ball (x a) (fineRadius u κ a) ∧ Locus.ArithmeticCost t d h ∧
        (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        Simultaneous (t i) (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  subst m
  rw [Subsingleton.elim i 0] at hx
  obtain ⟨ε,he,h⟩ := exists_simultaneous_returns hu hm hi hk hx
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨z,d,b,ht,hc,h,hs⟩ := ha
  refine ⟨fun _ => z,d,b,?_,hc,h,hs⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply (pi_norm_lt_iff (Real.exp_pos _)).mpr
  intro j
  rw [Subsingleton.elim j 0]
  exact ht

theorem lift_budget {k u δ : ℝ} {c d b : ℕ} {z : ℂ} (hk : 0 < k) (hu : 1 ≤ u) (he : 0 < δ)
    (hc : (1+(c:ℝ))^2 ≤ k^(δ/2)) (hb : (d:ℝ)*(b+u^δ) ≤ k^(1-δ))
    (hs : Simultaneous z (b+u^δ) (k^(1-δ))) :
    ((d*c:ℕ):ℝ)*((c*(1+b):ℕ)+u^(δ/2)) ≤ k^(1-δ/2) ∧
      Simultaneous z ((c*(1+b):ℕ)+u^(δ/2)) (k^(1-δ/2)) := by
  have hB : (c*(1+b):ℕ)+u^(δ/2) ≤ (1+(c:ℝ))*((b:ℝ)+u^δ) := by
    push_cast
    linarith [Real.rpow_le_rpow_of_exponent_le hu (show δ/2 ≤ δ by linarith),
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hu he.le) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) b]
  have hK : (1+(c:ℝ))^2 * k^(1-δ) ≤ k^(1-δ/2) := calc
    _ ≤ k^(δ/2)*k^(1-δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hk]; congr 1; ring
  refine ⟨?_,hs.rescale (by positivity) hB ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hK)⟩
  · calc
      _ ≤ ((d:ℝ)*(1+c))*((1+(c:ℝ))*(b+u^δ)) := by
        refine mul_le_mul ?_ hB (by positivity) (by positivity)
        push_cast
        linarith
      _ = (1+(c:ℝ))^2*((d:ℝ)*(b+u^δ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans hK
  · nlinarith only [Nat.cast_nonneg (α:=ℝ) c,sq_nonneg (c:ℝ)]

end
end ZilberPink.Precision.LineApprox

/-!
## One sequence for all admissible polynomial covers

The simultaneous projected packets always exist.
When two lifts encode the complete sheet point
equivariantly, they preserve that point as well.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)


namespace MaximalSystem

variable {j : Fin (dimension N.s) ↪ Fin n} {κ C : ℝ}

theorem exists_simultaneous_return (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hF : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)))
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a (j i)‖ ≤ C) :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ) (ε : ℝ), N.FineReturn κ j y ∧ 0 < ε ∧
      ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a) ∧
        (d a:ℝ)*(h a+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        LineApprox.Simultaneous (y a (j i)) (h a+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) ∧
        LineApprox.FullPackets (y a) (y a (j i)) (h a+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  classical
  obtain ⟨δ,hδ,hp⟩ := LineApprox.simultaneous_projection hu (fun i => hm (j i)) hj hκ hd i hx
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hc' := ((subpower_const hu.2 1).add hu.2 hc).pow 2
  let ε := δ/2
  let S := fun a (y : Vec n) (d h : ℕ) => N.OverFine κ j a y ∧ ArithmeticCost y d h ∧
    (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
      LineApprox.Simultaneous (y (j i)) (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε))
  have hw (a) : ∃ y d h, (∃ y d h, S a y d h) → S a y d h := by
    by_cases h : ∃ y d h, S a y d h
    · obtain ⟨y,d,h,h'⟩ := h
      exact ⟨y,d,h,fun _ => h'⟩
    exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose y d h hw using hw
  have he : ∀ᶠ a in (L : Filter ℕ), S a (y a) (d a) (h a) := by
    filter_upwards [hF,hp,hl,hu.2.eventually (eventually_ge_atTop 1),
      subpower_fineScale hu.2 (hu.1.trans_lt hκ) hc' (half_pos hδ)] with a hF hp hl ha hc
    apply hw
    obtain ⟨F⟩ := hF
    obtain ⟨t,d,h,ht,ha',hb,hs⟩ := hp
    refine ⟨F.lift t,d*c a,c a*(1+h),⟨F,t,ht,rfl⟩,F.lift_arithmeticCost hl ht ha',?_⟩
    rw [show F.lift t (j i) = t i from congrFun (F.projects _ ht) i]
    push_cast at hc
    have ha' : (1:ℝ) ≤ u a := by exact_mod_cast ha
    exact LineApprox.lift_budget (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha') _) ha' hδ hc hb hs
  refine ⟨y,d,h,ε,he.mono fun _ h => h.1,half_pos hδ,?_⟩
  filter_upwards [he] with a he
  exact ⟨he.2.1,he.2.2.1,he.2.2.2,he.2.2.2.fullPackets he.2.1⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus

/-! ## Applications to arithmetic comparison -/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


variable {P}

include hu hy in
theorem FineData.exists_simultaneous_probes (F : P.FineData) (hl : Locus.dimension P.N.s = 1)
    (i : Fin (Locus.dimension P.N.s)) :
    ∃ (v : ℕ → Vec ν) (c h : ℕ → ℕ) (ε : ℝ), P.N.FineReturn F.κ F.j v ∧ Gap I u g v ∧ 0 < ε ∧
      ∀ (C : ℝ) (T : X → Prop), M.Near x T →
        ∀ᶠ a in (I : Filter ℕ), Locus.ArithmeticCost (v a) (c a) (h a) ∧
          (c a:ℝ) * (h a + (u a:ℝ)^ε) ≤ (fineScale u F.κ a)^(1-ε) ∧
          LineApprox.Simultaneous (v a (F.j i)) (h a + (u a:ℝ)^ε) ((fineScale u F.κ a)^(1-ε)) ∧
          LineApprox.FullPackets (v a) (v a (F.j i)) (h a + (u a:ℝ)^ε) ((fineScale u F.κ a)^(1-ε)) ∧
          ‖1-D.marking (v a)‖ ≤ Real.exp (-C * fineScale u F.κ a) ∧
          T ((L.g ∘ L.q ∘ FrameTuple.base n r) (v a)) ∧ P.ProbeAt F.R a (v a) := by
  have ht := tendsto_pi_nhds.mp (P.limit hu hy)
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (ht i)
  have hb := (ht (F.j i)).norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨v,c,h,ε,hv,he,hcost⟩ := P.N.exists_simultaneous_return hu hm F.independent F.above
    (F.sheet.mono fun _ h => h.1) hl i (hb.mono fun _ h => h.le)
  refine ⟨v,c,h,ε,hv,hv.gap hu hm P.gap F.above,he,fun C T hT => ?_⟩
  filter_upwards [hv,hcost,F.discrepancy C,F.probes T hT] with a hv hC hd hp
  exact ⟨hC.1,hC.2.1,hC.2.2.1,hC.2.2.2,hd _ hv,hp _ hv⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
