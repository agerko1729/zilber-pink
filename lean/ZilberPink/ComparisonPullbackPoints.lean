import ZilberPink.ComparisonPullbackImage
import ZilberPink.ComparisonTracePoints

/-!
# Changing reference and pulling back point estimates

The estimate applies to the arithmetic points of the selected
input that map to arithmetic points of the target test set.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Precision IntegralImages
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    {V : Variation N r} {A : Set X} {B : Set T}

theorem MarkedPointBits.at_reference (h : V.MarkedPointBits B) (y : T) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ x ∈ B,
      let Z := N.pointsOf (fun _ => x) 0
      Z ∈ N.chartBounded b → ∃ t : V.GenericMark y Z, t.height ≤ 2^H b := by
  obtain ⟨z,H,hH,hb⟩ := h
  letI := N.pathConnected_points
  let γ := PathConnectedSpace.somePath (N.point z) (N.point y)
  obtain ⟨d,hd⟩ := V.rebase_height γ
  refine ⟨fun b => (3+H b)*d,((subpower_const tendsto_id 3).add tendsto_id hH).mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [hb] with b hb x hx Z hc
  obtain ⟨t,he⟩ := hb _ hx hc
  refine ⟨t.rebase γ,(hd Z t).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have hp : 1 ≤ 2^(H b) := one_le_pow₀ (by decide)
  exact (show 2+t.height ≤ 3*2^(H b) by omega).trans (mul_pow_le (by decide) 3 _)

theorem GenericMark.pullback_point (hf : M.RegularInCharts N f) {x z : X}
    (s : V.GenericMark (f z) (N.pointsOf (fun _ => f x) 0)) :
    ∃ t : (V.pullback hf).GenericMark z (M.pointsOf (fun _ => x) 0), t.height = s.height := by
  have he : s.x = f x := s.mem
  let t : (V.pullback hf).GenericMark z (M.pointsOf (fun _ => x) 0) :=
    ⟨x,mem_singleton x,Legendre.CM.maximal_at_singleton _ x,s.e,s.integral,by
      intro v u
      change pairing (V.Q (f z)) _ _ = pairing (V.Q (f x)) v u
      rw [s.isometry,he]⟩
  refine ⟨t,?_⟩
  change Tensor.pointBasisHeight V.weight V.label (s.e.l * V.H (f x) (f x)) =
    Tensor.pointBasisHeight V.weight V.label (s.e.l * V.H s.x s.x)
  rw [he]

theorem MarkedPointBits.pullback (h : V.MarkedPointBits B) (hf : M.RegularInCharts N f)
    (hM : M.StableOverAlgebraics) (hN : N.StableOverAlgebraics)
    (ha : ∀ x ∈ A, Chow.DefinedOverAlgebraics M.chow {x} → f x ∈ B ∧ Chow.DefinedOverAlgebraics N.chow {f x}) :
    (V.pullback hf).MarkedPointBits A := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨H,hH,hb⟩ := h.at_reference (f z)
  obtain ⟨e,he⟩ := hf.point_chartBounded hM hN
  let k := 2*e+1
  have hk : 0 < k := by unfold k; omega
  let w := fun b : ℕ => b^k
  have hw : Tendsto w atTop atTop := tendsto_atTop.mpr fun c =>
    (eventually_ge_atTop c).mono fun b hb => hb.trans (Nat.le_self_pow hk.ne' _)
  have ht : Subpower atTop (H ∘ w) w := fun j => hw.eventually (hH j)
  refine ⟨z,H ∘ w,ht.of_power_scale hk (.of_forall fun _ => le_rfl),?_⟩
  filter_upwards [eventually_ge_atTop 2,hw.eventually hb] with b h₂ hb x hx Z hc
  obtain ⟨hh,hg⟩ := ha x hx (hM.defined_of_chartBounded hc)
  have hle : (2+b)^e ≤ w b := calc
    _ ≤ (b^2)^e := Nat.pow_le_pow_left (by nlinarith only [h₂]) _
    _ = b^(2*e) := (pow_mul _ _ _).symm
    _ ≤ w b := Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  obtain ⟨s,hs⟩ := hb (f x) hh (N.chartBounded_mono hle (he b x hc hg))
  obtain ⟨t,ht⟩ := s.pullback_point hf
  exact ⟨t,ht.le.trans hs⟩

end
end ZilberPink.Coordinates.Variation
