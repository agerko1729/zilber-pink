import ZilberPink.ConeFiberPolynomial
import ZilberPink.ConeProjection
import ZilberPink.FiberImage
import ZilberPink.FiberPolynomial

/-!
# A hypersurface and the projection of the remaining cone

The generic fiber equation leaves a remainder whose projection
has constructible germs and empty interior. For an analytic cone
the whole hypersurface lies in the cone. The image of the cone
under projection along any exterior direction is an analytic cone.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter MvPolynomial Set Weierstrass
open scoped Topology

variable {d : ℕ} {S : Set (Vec (d + 1))} (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))

private theorem nonzero_over {x : Vec d} (hx : x ≠ 0) (w : ℂ) : e (x, w) ≠ 0 :=
  fun h => hx (congrArg Prod.fst (e.map_eq_zero_iff.mp h))

namespace Cone

variable (hs : ∀ u ∈ S, ∀ a : ℂ, a ≠ 0 → a • u ∈ S)

include hs in
private theorem preimage_smul : ∀ u ∈ e ⁻¹' S, ∀ a : ℂ, a ≠ 0 → a • u ∈ e ⁻¹' S := by
  intro u hu a ha
  change e (a • u) ∈ S
  rw [map_smul]
  exact hs _ hu a ha

include hs in
private theorem projection_smul : ∀ u ∈ projection e S, ∀ a : ℂ, a ≠ 0 → a • u ∈ projection e S := by
  rintro x ⟨w, hw⟩ a ha
  exact ⟨a * w, preimage_smul e hs (x, w) hw a ha⟩

include hs in
private theorem growth (he : e (0, 1) ∉ closure S) :
    ∃ C : ℝ, ∀ u ∈ e ⁻¹' S, ‖u.2‖ ≤ C * ‖u.1‖ := by
  have h : (0, 1) ∉ closure (e ⁻¹' S) := by
    intro ht
    exact he (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage e.continuous) ht)
  obtain ⟨C, _, hb⟩ := cone_height_bound (preimage_smul e hs) h
  exact ⟨C, hb⟩

private theorem empty_interior_of_generic (hd : 0 < d) {T : Set (Vec d)}
    (h : ∀ x ≠ 0, ∀ᶠ y in generic x, y ∉ T) : interior T = ∅ := by
  letI : NeZero d := ⟨hd.ne'⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy, hn⟩ := (infinite_of_mem_nhds x (isOpen_interior.mem_nhds hx)).exists_notMem_finite
    (finite_singleton (0 : Vec d))
  have hm : ∀ᶠ z in generic y, z ∈ T := generic_le_nhds (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨_, hz, hne⟩ := (hm.and (h y hn)).exists
  exact hne hz

include hs in
private theorem generic_fibers
    (hc : ∀ x ≠ 0, ConstructibleAt S x) (he : e (0, 1) ∉ closure S)
    (hv : ∀ x ≠ 0, ∀ w, Vertical (e ⁻¹' S) x w) :
    ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), q.Monic ∧
      (∀ x ≠ 0, ∀ᶠ y in generic x, ∀ w, e (y, w) ∈ S ↔ q.eval₂ (eval y) w = 0) ∧
      ∀ (y : Vec d) (w a : ℂ), a ≠ 0 →
        q.eval₂ (eval (a • y)) (a * w) = a ^ q.natDegree * q.eval₂ (eval y) w := by
  obtain ⟨C, hC⟩ := growth e hs he
  have hcon (x : Vec d) (hx : x ≠ 0) (w : ℂ) : ConstructibleAt (e ⁻¹' S) (x, w) :=
    (hc _ (nonzero_over e hx w)).preimage (e.toContinuousLinearMap.analyticAt _) rfl
  obtain ⟨L, hL, hb, ha⟩ := exists_fiber_list (fun x _ => boundedNear_of_growth hC x) hv hcon
  have hsc := preimage_smul e hs
  have hh := cone_fiber_card_bound hsc hL hb
  obtain ⟨q, hm, hq, hd⟩ := fiber_polynomial L ha hh
    ⟨C, fun x hx z hz => hC (x, z) ((hL x hx z).mp hz)⟩
    (fun _ hx _ ha' => cone_fiber_smul hsc hL hx ha')
  refine ⟨q, hm, fun x hx => ?_, hd⟩
  filter_upwards [hq x hx, (eventually_ne_nhds hx).filter_mono generic_le_nhds] with y hy hn w
  rw [hy]
  change (y, w) ∈ e ⁻¹' S ↔ _
  rw [← hL y hn w]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- A homogeneous equation accounts for every generic fiber.
The projection of what remains is constructible off the origin
and has empty interior. -/
theorem exists_residual (hd : 0 < d) (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))
    (hs : ∀ u ∈ S, ∀ a : ℂ, a ≠ 0 → a • u ∈ S)
    (hc : ∀ x ≠ 0, ConstructibleAt S x) (he : e (0, 1) ∉ closure S)
    (hv : ∀ x ≠ 0, ∀ w, Vertical (e ⁻¹' S) x w) :
    ∃ (p : MvPolynomial (Fin (d + 1)) ℂ) (N : ℕ), p ≠ 0 ∧
      (∀ y (a : ℂ), a ≠ 0 → eval (a • y) p = a ^ N * eval y p) ∧
      (AnalyticCone S → {y | eval y p = 0} ⊆ S) ∧
      let R := projection e {v ∈ S | eval v p ≠ 0}
      (∀ u ∈ R, ∀ a : ℂ, a ≠ 0 → a • u ∈ R) ∧ (∀ x ≠ 0, ConstructibleAt R x) ∧ interior R = ∅ := by
  obtain ⟨q, hm, hg, hh⟩ := generic_fibers e hs hc he hv
  obtain ⟨p, hp, hpq, hscale, hsub⟩ := polynomial_of_generic_fibers e hm hg hh
  let T := {v ∈ S | eval v p ≠ 0}
  have hT : e ⁻¹' T ⊆ e ⁻¹' S := fun _ ht => ht.1
  refine ⟨p, q.natDegree, hp, hscale, hsub, ?_, ?_, ?_⟩
  · apply projection_smul
    rintro u ⟨hu, hn⟩ a ha
    refine ⟨hs u hu a ha, ?_⟩
    rw [hscale u a ha]
    exact mul_ne_zero (pow_ne_zero _ ha) hn
  · intro x hx
    obtain ⟨C, hC⟩ := growth e hs he
    refine image_constructible ((boundedNear_of_growth hC x).mono hT) (fun w => (hv x hx w).mono hT) ?_
    intro w
    have ha : AnalyticAt ℂ (fun y => eval y p) (e (x, w)) :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
    have ht : ConstructibleAt T (e (x, w)) :=
      (hc _ (nonzero_over e hx w)).inter (ConstructibleAt.zero ha).compl
    exact ht.preimage (e.toContinuousLinearMap.analyticAt _) rfl
  · apply empty_interior_of_generic hd
    intro x hx
    filter_upwards [hg x hx] with y hy
    rintro ⟨w, hw, hn⟩
    exact hn ((hpq y w).trans ((hy w).mp hw))

end Cone

namespace AnalyticCone

variable (hS : AnalyticCone S)

include hS in
private theorem preimage_zeros {x : Vec d} (hx : x ≠ 0) (w : ℂ) : ZerosAt (e ⁻¹' S) (x, w) :=
  (hS.equations _ (nonzero_over e hx w)).preimage (e.toContinuousLinearMap.analyticAt _) rfl

include hS in
private theorem vertical (he : e (0, 1) ∉ S) (x : Vec d) (hx : x ≠ 0) (w : ℂ) :
    Vertical (e ⁻¹' S) x w :=
  vertical_of_equations (preimage_zeros e hS hx w) (hS.frequently_notMem_line e he hx w)

/-- An exterior direction gives an analytic projected cone. -/
theorem analytic_projection (hS : AnalyticCone S) (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1))
    (he : e (0, 1) ∉ S) : AnalyticCone (Cone.projection e S) := by
  have h₀ : 0 ∈ Cone.projection e S := ⟨0, by rw [Prod.mk_zero_zero, map_zero]; exact hS.zero_mem⟩
  have hs : ∀ u ∈ S, ∀ a : ℂ, a ≠ 0 → a • u ∈ S := fun u hu a _ => hS.smul_mem u hu a
  refine ⟨h₀, ?_, fun x hx => ?_⟩
  · intro u hu a
    by_cases ha : a = 0
    · rwa [ha, zero_smul]
    exact Cone.projection_smul e hs u hu a ha
  · obtain ⟨C, hC⟩ := Cone.growth e hs (by rwa [hS.isClosed.closure_eq])
    exact image_zeros (boundedNear_of_growth hC x) (vertical e hS he x hx) (preimage_zeros e hS hx)

theorem containsHypersurface_of_full (hS : AnalyticCone S) (hd : 0 < d)
    (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (he : e (0, 1) ∉ S) (hf : Cone.projection e S = univ) :
    Cone.ContainsHypersurface S := by
  obtain ⟨q, hm, hg, hh⟩ := Cone.generic_fibers e (fun u hu a _ => hS.smul_mem u hu a)
    (fun x hx => (hS.equations x hx).constructible) (by rwa [hS.isClosed.closure_eq]) (vertical e hS he)
  exact Cone.containsHypersurface_of_generic_fibers e hS hm hg hh hd hf

theorem exists_residual (hS : AnalyticCone S) (hd : 0 < d)
    (e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1)) (he : e (0, 1) ∉ S) :
    ∃ (p : MvPolynomial (Fin (d + 1)) ℂ) (N : ℕ), p ≠ 0 ∧
      (∀ y (a : ℂ), a ≠ 0 → eval (a • y) p = a ^ N * eval y p) ∧
      {y | eval y p = 0} ⊆ S ∧
      let R := Cone.projection e {v ∈ S | eval v p ≠ 0}
      (∀ u ∈ R, ∀ a : ℂ, a ≠ 0 → a • u ∈ R) ∧ (∀ x ≠ 0, ConstructibleAt R x) ∧ interior R = ∅ := by
  obtain ⟨p, N, hp, hh, hsub, hr⟩ := Cone.exists_residual hd e
    (fun u hu a _ => hS.smul_mem u hu a) (fun x hx => (hS.equations x hx).constructible)
    (by rwa [hS.isClosed.closure_eq]) (vertical e hS he)
  exact ⟨p, N, hp, hh, hsub hS, hr⟩

end AnalyticCone
end ZilberPink.Coordinates
