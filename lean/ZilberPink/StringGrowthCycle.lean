import ZilberPink.ACQLog

/-!
# Changing between a logarithm and its difference on the same cyclic subspace

The polynomial unit from `ACQLog` and its inverse preserve every
invariant subspace. This allows bounds solely in terms of the original
string to be used even with moving reference heights.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Growth

open Matrix NormedSpace Set
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {N : Mat r}

private theorem invariant_pow (S : Submodule ℂ (Vec r)) {A : Mat r} (h : MapsTo A.mulVec S S)
    (n : ℕ) : MapsTo (A^n).mulVec S S := by
  intro v hv
  induction n with
  | zero => simpa using hv
  | succ n ih => rw [pow_succ',← mulVec_mulVec]; exact h ih

private theorem mem_of_image (S : Submodule ℂ (Vec r)) {A : Mat r} (h : MapsTo A.mulVec S S)
    (hi : Function.Injective A.mulVec) {v : Vec r} (hv : A.mulVec v ∈ S) : v ∈ S := by
  let f : S →ₗ[ℂ] S := (A.mulVecLin.comp S.subtype).codRestrict S (fun v => h v.property)
  have hg : Function.Injective f := fun x y he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hg ⟨_,hv⟩
  exact (hi (congrArg Subtype.val hx)) ▸ x.property

private theorem factor (h : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N) :
    ∃ P : Mat r, IsUnit P ∧ Commute N P ∧ P.map (starRingEnd ℂ) = P ∧ exp N - 1 = N * P ∧
      ∀ (S : Submodule ℂ (Vec r)), MapsTo N.mulVec S S → MapsTo P.mulVec S S := by
  obtain ⟨n,hn⟩ := h
  let B := ∑ i ∈ Finset.range n, ((2+i).factorial:ℂ)⁻¹ • N^i
  have he : exp N = 1 + N + N^2 * B := by
    have he' : exp N = ∑ i ∈ Finset.range (2+n), (i.factorial:ℂ)⁻¹ • N^i := by
      rw [exp_eq_tsum ℂ]
      apply tsum_eq_sum
      intro i hi
      have hh : n ≤ i := by simp only [Finset.mem_range,not_lt] at hi; omega
      rw [pow_eq_zero_of_le hh hn,smul_zero]
    rw [he',Finset.sum_range_add]
    congr 1
    · simp [Finset.sum_range_succ]
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,← pow_add]
  have hb : Commute N B := by
    change N * B = B * N
    unfold B
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,smul_mul_assoc,← pow_succ',← pow_succ]
  have hc : (starRingEnd ℂ).mapMatrix B = B := by
    unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j k
    change (starRingEnd ℂ) (((2+i).factorial:ℂ)⁻¹ * (N^i) j k) = _
    rw [map_mul,map_inv₀,map_natCast,show (starRingEnd ℂ) ((N^i) j k) = (N^i) j k from
      congrArg (fun T : Mat r => T j k) (real_pow hr i)]
    rfl
  have hu : IsNilpotent (N * B) := ⟨n,by rw [hb.mul_pow,hn,zero_mul]⟩
  refine ⟨1+N*B,hu.isUnit_one_add,(Commute.one_right _).add_right ((Commute.refl N).mul_right hb),?_,?_⟩
  · change (starRingEnd ℂ).mapMatrix (1+N*B) = _
    rw [map_add,map_one,map_mul,show (starRingEnd ℂ).mapMatrix N = N from hr,hc]
  constructor
  · rw [he]
    noncomm_ring
  intro S hS v hv
  rw [add_mulVec,one_mulVec,← mulVec_mulVec]
  refine S.add_mem hv (hS ?_)
  rw [show B = _ from rfl,sum_mulVec]
  refine S.sum_mem fun i _ => ?_
  rw [smul_mulVec]
  exact S.smul_mem _ (invariant_pow S hS i hv)

noncomputable def cycle (N : Mat r) (v : Vec r) : Submodule ℂ (Vec r) :=
  Submodule.span ℂ (range fun j : ℕ => (N^j).mulVec v)

private theorem invariant_cycle (v : Vec r) : MapsTo N.mulVec (cycle N v) (cycle N v) := by
  change cycle N v ≤ (cycle N v).comap N.mulVecLin
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  change N.mulVec ((N^j).mulVec v) ∈ cycle N v
  rw [mulVec_mulVec,← pow_succ']
  exact Submodule.subset_span ⟨j+1,rfl⟩

theorem represents (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N) {v : Vec r}
    (hv : star v = v) {l j : ℕ} (hl : (N^(l+1)).mulVec v = 0) :
    ∃ u : Vec r, star u = u ∧ diff (exp N) (l+1) u = 0 ∧ diff (exp N) j u = (N^j).mulVec v ∧
      ∀ i, ∃ b ∈ cycle N v, diff (exp N) i u = (N^i).mulVec b := by
  obtain ⟨P,hP,hc,hR,he,hS⟩ := factor hn hr
  let u := (P^j)⁻¹.mulVec v
  have hu : (P^j).mulVec u = v := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hP.pow j)),one_mulVec]
  have hi := mulVec_injective_of_isUnit (hP.pow j)
  have hv' : (N^(l+1)).mulVec u = 0 := by
    apply hi
    rw [mulVec_mulVec,← (hc.pow_pow _ _).eq,← mulVec_mulVec,hu,hl,mulVec_zero]
  refine ⟨u,hi ?_,?_,?_⟩
  · rw [← star_action (real_pow hR j),hu,hv]
  · rw [diff,he,hc.eq,hc.symm.mul_pow,← mulVec_mulVec,hv',mulVec_zero]
  constructor
  · rw [diff,he,hc.mul_pow,← mulVec_mulVec,hu]
  have hP' := invariant_pow (cycle N v) (hS _ (invariant_cycle v))
  have hv' : u ∈ cycle N v := mem_of_image _ (hP' j) hi (by rw [hu]; exact Submodule.subset_span ⟨0,by simp⟩)
  intro i
  exact ⟨_,hP' i hv',by rw [diff,he,hc.mul_pow,← mulVec_mulVec]⟩

end ZilberPink.Coordinates.WeightEstimate.Growth
