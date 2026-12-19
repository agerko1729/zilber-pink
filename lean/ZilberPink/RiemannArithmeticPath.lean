import ZilberPink.RiemannArithmeticSpecialize
import ZilberPink.TupleChart

/-!
# Paths to algebraic tuples in invariant constructible sets
-/

namespace ZilberPink.AffineTest

open Set Filter Function Coordinates
open scoped Topology

private theorem Test.path_fin {n : ℕ} {S : Set (Vec n)} (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ x ∈ S, σ ∘ x ∈ S) {x : Vec n} (hx : x ∈ S) :
    ∃ y : Vec n, (∀ i, IsAlgebraic ℚ (y i)) ∧ JoinedIn S x y := by
  obtain ⟨d,⟨C⟩⟩ := Specialization.exists_chart x
  have ht : Tendsto C.g (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : ∀ᶠ u in 𝓝 (0 : Vec d), ContinuousAt C.g u ∧ C.g u ∈ S := by
    filter_upwards [C.analytic.eventually_analyticAt,C.lands,ht.eventually (h.eventually_specializes hs hx)] with u hu hl hr
    exact ⟨hu.continuousAt,hr hl⟩
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp he
  let B := Metric.ball (0 : Vec d) r
  let q := fun y : Vec n => y ∘ C.idx - x ∘ C.idx
  have hq : Continuous q := (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const
  have hb : q x ∈ B := by simpa only [q,sub_self] using Metric.mem_ball_self hr
  have hh : ∀ᶠ y in 𝓝 x, q y ∈ B ∧ (Specialization.Specializes x y → C.g (q y) = y) :=
    Filter.Eventually.and (hq.continuousAt (Metric.isOpen_ball.mem_nhds hb)) C.recover
  obtain ⟨y,⟨hy,hye⟩,ha,hy'⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense x) _ hh
  have hz : (0 : Vec d) ∈ B := Metric.mem_ball_self hr
  have hc := ((convex_ball (0 : Vec d) r).isPathConnected ⟨_,hz⟩).joinedIn _ hz _ hy
  have hp : JoinedIn S (C.g 0) (C.g (q y)) :=
    (hc.map_continuousOn (fun u hu => (hg hu).1.continuousWithinAt)).mono
      (image_subset_iff.mpr fun _ hu => (hg hu).2)
  rw [C.center,hye hy'] at hp
  exact ⟨y,ha,hp⟩

theorem Test.exists_algebraic_path {I : Type} [Finite I] {S : Set (I → ℂ)} (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ a ∈ S, σ ∘ a ∈ S) (x : S) :
    ∃ y : S, (∀ i, IsAlgebraic ℚ (y.val i)) ∧ Joined x y := by
  classical
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let p : Vec (Fintype.card I) → (I → ℂ) := fun y => y ∘ e
  let a := x.val ∘ e.symm
  have he : p a = x.val := funext fun i => congrArg x.val (e.symm_apply_apply i)
  have hT : Test (p ⁻¹' S) := h.preimage fun i => Expression.proj (e i)
  have ha : a ∈ p ⁻¹' S := show p a ∈ S by rw [he]; exact x.property
  obtain ⟨b,hb,hj⟩ := hT.path_fin (fun σ z hz => hs σ (p z) hz) ha
  have hc : Continuous p := continuous_pi fun i => continuous_apply (e i)
  have hxy := (hj.map_continuousOn hc.continuousOn).mono (image_preimage_subset p S)
  rw [he] at hxy
  exact ⟨⟨p b,hxy.target_mem⟩,fun i => hb (e i),hxy.joined_subtype⟩

end ZilberPink.AffineTest
